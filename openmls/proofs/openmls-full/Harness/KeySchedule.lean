/- `test_vectors/key-schedule.json`: same checks as the Rust
`schedule::tests_and_kats::kats::key_schedule::run_test_vector`. For each epoch,
build the group context, derive the joiner secret from commit secret and init
secret, run the key schedule (`init`, `welcome`, `add_context`, `epoch_secrets`)
with the PSK secret of the vector, and compare: joiner, welcome, group context
bytes, the nine epoch secrets / keys, the external public key and the exported
secret. Test-only constructors (`from_slice`, `from` between secret wrappers) are
structure literals around `Secret::from_slice`. Ciphersuites the provider does not
support are skipped (as in Rust). `key-schedule-pq.json` needs the PQ ciphersuites
(feature `draft-ietf-mls-pq-ciphersuites`): not run, as in the default Rust build. -/
import Harness.Common
import OpenmlsFull.Extraction.Funs
open Lean (Json)
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open openmls

namespace Harness.KeySchedule

/-- Compare a secret with a hex field of `j`. -/
def expectSecret (what : String) (s : ciphersuite.secret.Secret) (j : Json) (k : String) :
    ExceptT String (StateM Nat) Unit := do
  expectEq what (← lift' (secretBytes s)) (← lift' (hexField j k))

def epoch {T : Type} (C : openmls_traits.crypto.OpenMlsCrypto T) (crypto : T)
    (cs : openmls_traits.types.Ciphersuite) (groupId : Slice Std.U8)
    (initSecret : schedule.InitSecret) (ctr : Nat) (e : Json) :
    ExceptT String (StateM Nat) schedule.InitSecret := do
  let commit : schedule.CommitSecret := { secret := ← lift' (secretField e "commit_secret") }
  let gid ← lift' (run (group.GroupId.from_slice groupId))
  let exts ← lift' (run (extensions.Extensions.empty
    group.group_context.GroupContext.Insts.OpenmlsExtensionsExtensionValidatorExtensionTypeNotValidInGroupContextError))
  let gc ← lift' (run (group.group_context.GroupContext.new
    (core.convert.Into.Blanket group.GroupEpoch.Insts.CoreConvertFromU64) cs gid
    (⟨BitVec.ofNat 64 ctr⟩ : Std.U64) (← lift' (vecField e "tree_hash"))
    (← lift' (vecField e "confirmed_transcript_hash")) exts))
  let gcBytes ← lift' (run (tls_codec.Serialize.tls_serialize_detached.default
    group.group_context.GroupContext.Insts.Tls_codecSerialize gc))
  let gcBytes ← match gcBytes with
    | .Ok b => pure b | .Err _ => throw "serializing the group context: Err"
  let joiner ← lift' (unwrapRes "JoinerSecret::new"
    (schedule.JoinerSecret.new C
      (core.convert.Into.Blanket (core.option.Option.Insts.CoreConvertFrom schedule.CommitSecret))
      crypto cs commit initSecret gcBytes))
  expectSecret "joiner_secret" joiner.secret e "joiner_secret"
  let psk : schedule.psk.PskSecret := { secret := ← lift' (secretField e "psk_secret") }
  let ks ← lift' (unwrapRes "KeySchedule::init" (schedule.KeySchedule.init C cs crypto joiner psk))
  let welcome ← lift' (unwrapRes "KeySchedule::welcome" (schedule.KeySchedule.welcome C ks crypto cs))
  expectSecret "welcome_secret" welcome.secret e "welcome_secret"
  expectEq "group_context" (toNats gcBytes) (← lift' (hexField e "group_context"))
  let (r, ks) ← lift' (run (schedule.KeySchedule.add_context C ks crypto gcBytes))
  match r with | .Ok _ => pure () | .Err _ => throw "KeySchedule::add_context: Err"
  let (r, _ks) ← lift' (run (schedule.KeySchedule.epoch_secrets C ks crypto cs))
  let es := (← match r with | .Ok x => pure x | .Err _ => throw "KeySchedule::epoch_secrets: Err").epoch_secrets
  expectSecret "init_secret" es.init_secret.secret e "init_secret"
  expectSecret "sender_data_secret" es.sender_data_secret.secret e "sender_data_secret"
  expectSecret "encryption_secret" es.encryption_secret.secret e "encryption_secret"
  expectSecret "exporter_secret" es.exporter_secret.secret e "exporter_secret"
  expectSecret "epoch_authenticator" es.epoch_authenticator.secret e "epoch_authenticator"
  expectSecret "external_secret" es.external_secret.secret e "external_secret"
  expectSecret "confirmation_key" es.confirmation_key.secret e "confirmation_key"
  expectSecret "membership_key" es.membership_key.secret e "membership_key"
  expectSecret "resumption_psk" es.resumption_psk.secret e "resumption_psk"
  let kp ← lift' (unwrapRes "derive_external_keypair"
    (schedule.ExternalSecret.derive_external_keypair C es.external_secret crypto cs))
  expectEq "external_pub" (toNats kp.«public») (← lift' (hexField e "external_pub"))
  let ex ← lift' (e.getObjVal? "exporter")
  let label ← lift' ((← lift' (ex.getObjVal? "label")).getStr?)
  let len ← lift' (natField ex "length")
  let lbl : Str := if h : label.toByteArray.size ≤ U32.max then toStr label h else toStr "label too long"
  let exported ← lift' (unwrapRes "derive_exported_secret"
    (schedule.ExporterSecret.derive_exported_secret C es.exporter_secret cs crypto lbl
      (← lift' (sliceField ex "context")) ⟨BitVec.ofNat _ len⟩))
  expectSecret "exporter.secret" exported ex "secret"
  pure es.init_secret

def element {T : Type} (C : openmls_traits.crypto.OpenMlsCrypto T) (crypto : T)
    (cs : openmls_traits.types.Ciphersuite) (j : Json) : ExceptT String (StateM Nat) Unit := do
  let groupId ← lift' (sliceField j "group_id")
  let mut init : schedule.InitSecret := { secret := ← lift' (secretField j "initial_init_secret") }
  let epochs ← lift' ((← lift' (j.getObjVal? "epochs")).getArr?)
  for h : ctr in [0:epochs.size] do
    init ← epoch C crypto cs groupId init ctr epochs[ctr]

def main {T : Type} (C : openmls_traits.crypto.OpenMlsCrypto T) (crypto : T) (path : String) :
    IO Bool := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let elems ← IO.ofExcept j.getArr?
  let mut o : Outcome := { label := "key-schedule" }
  let mut skippedSuites : List Nat := []
  for h : i in [0:elems.size] do
    traceElement "key-schedule" i
    let e := elems[i]
    let csn ← IO.ofExcept (natField e "cipher_suite")
    match ciphersuiteOf csn with
    | some cs =>
      if supported C crypto cs then o := o.element i (element C crypto cs e)
      else skippedSuites := csn :: skippedSuites
    | none => o := { o with failed := o.failed.push s!"element {i}: unknown ciphersuite {csn}" }
  if !skippedSuites.isEmpty then
    let msg := s!"{skippedSuites.length} elements with unsupported ciphersuites {skippedSuites.reverse.eraseDups}"
    o := { o with skipped := o.skipped.push msg }
  o.report

end Harness.KeySchedule
