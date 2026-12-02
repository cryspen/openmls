/- `test_vectors/messages.json` (RFC 9420 test vectors): every message kind
must deserialize (`tls_deserialize_exact`) and re-serialize
(`tls_serialize_detached`) to the same bytes. Same checks as the Rust
`kats::messages::run_test_vector`; like it, the `re_init`, `external_init` and
`group_context_extensions` proposals are not checked. No crypto involved. -/
import Lean.Data.Json
import Harness.Bytes
import OpenmlsFull.Extraction.Funs
open Lean (Json)
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open openmls

namespace Harness.Messages

def asRef := core.Slice.Insts.CoreConvertAsRefSlice Std.U8

/-- Deserialize `input` exactly and serialize the result again. -/
def roundTrip {T : Type} (D : tls_codec.Deserialize T) (S : tls_codec.Serialize T)
    (input : Slice Std.U8) : Except String (List Nat) := do
  match ← run (tls_codec.Deserialize.tls_deserialize_exact.default D asRef input) with
  | .Err e => .error s!"deserialization error"
  | .Ok v =>
    match ← run (tls_codec.Serialize.tls_serialize_detached.default S v) with
    | .Err e => .error s!"serialization error"
    | .Ok out => pure (toNats out)

/-- `GroupSecrets` has no `Serialize` impl: re-encode with `new_encoded`. -/
def groupSecrets (input : Slice Std.U8) : Except String (List Nat) := do
  match ← run (tls_codec.Deserialize.tls_deserialize_exact.default
      messages.GroupSecrets.Insts.Tls_codecDeserialize asRef input) with
  | .Err e => .error s!"deserialization error"
  | .Ok gs =>
    match ← run (messages.GroupSecrets.new_encoded gs.joiner_secret gs.path_secret gs.psks) with
    | .Err e => .error s!"serialization error"
    | .Ok out => pure (toNats out)

def mlsMessage := roundTrip framing.message_in.MlsMessageIn.Insts.Tls_codecDeserialize
  framing.message_in.MlsMessageIn.Insts.Tls_codecSerialize

def ratchetTree := roundTrip
  (tls_codec.alloc.vec.Vec.Insts.Tls_codecDeserialize
    (tls_codec.core.option.Option.Insts.Tls_codecDeserialize
      treesync.node.NodeIn.Insts.Tls_codecDeserialize))
  (tls_codec.alloc.vec.Vec.Insts.Tls_codecSerialize
    (tls_codec.core.option.Option.Insts.Tls_codecSerialize
      treesync.node.NodeIn.Insts.Tls_codecSerialize)
    (core.option.Option.Insts.CoreFmtDebug treesync.node.NodeIn.Insts.CoreFmtDebug))

/-- The checked fields, in the order of the Rust runner. -/
def checks : List (String × (Slice Std.U8 → Except String (List Nat))) := [
  ("mls_welcome", mlsMessage),
  ("mls_group_info", mlsMessage),
  ("mls_key_package", mlsMessage),
  ("ratchet_tree", ratchetTree),
  ("group_secrets", groupSecrets),
  ("add_proposal", roundTrip messages.proposals_in.AddProposalIn.Insts.Tls_codecDeserialize
    messages.proposals_in.AddProposalIn.Insts.Tls_codecSerialize),
  ("update_proposal", roundTrip messages.proposals_in.UpdateProposalIn.Insts.Tls_codecDeserialize
    messages.proposals_in.UpdateProposalIn.Insts.Tls_codecSerialize),
  ("remove_proposal", roundTrip messages.proposals.RemoveProposal.Insts.Tls_codecDeserialize
    messages.proposals.RemoveProposal.Insts.Tls_codecSerialize),
  ("pre_shared_key_proposal", roundTrip
    messages.proposals.PreSharedKeyProposal.Insts.Tls_codecDeserialize
    messages.proposals.PreSharedKeyProposal.Insts.Tls_codecSerialize),
  ("commit", roundTrip messages.CommitIn.Insts.Tls_codecDeserialize
    messages.CommitIn.Insts.Tls_codecSerialize),
  ("public_message_application", mlsMessage),
  ("public_message_proposal", mlsMessage),
  ("public_message_commit", mlsMessage),
  ("private_message", mlsMessage)]

def runVector (idx : Nat) (o : Outcome) (j : Json) (onlyField : Option String := none) : Outcome := Id.run do
  let mut o := o
  for (field, f) in checks do
    if onlyField.isSome && onlyField != some field then continue
    let ctx := s!"vector {idx}, {field}"
    let r : Except String Bool := do
      let expected ← unhex (← (← j.getObjVal? field).getStr?)
      let got ← f (← bytes expected)
      pure (got == expected)
    match r with
    | .ok b => o := o.check b s!"{ctx}: re-encoding differs"
    | .error e => o := o.check false s!"{ctx}: {e}"
  o

def main (path : String) (limit : Option Nat := none) (onlyField : Option String := none) : IO Bool := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let vs ← IO.ofExcept j.getArr?
  let vs := match limit with | some n => vs.extract 0 n | none => vs
  let mut o : Outcome := { label := "messages" }
  let mut idx := 0
  for v in vs do
    o := runVector idx o v onlyField
    idx := idx + 1
  o.report

end Harness.Messages
