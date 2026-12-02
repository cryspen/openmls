/- Test-vector harness for the openmls-full extraction.
Usage (from `lean/`): `Harness/run.sh <test_vectors dir>`, i.e.
`lake env lean --load-dynlib=.lake/ffi/libopenmls_harness_ffi.so --run Harness/Main.lean <dir>`
(the dynamic library is the FFI crypto provider, `Crypto.lean`, needed by the vectors
that hash, derive keys, ...). Optional second argument: the vectors to run, a
comma-separated list of names (default: all). -/
import Harness.TreeMath
import Harness.Deserialization
import Harness.Messages
import Harness.Crypto
import Harness.SecretTree
import Harness.KeySchedule
import Harness.PskSecret
import Harness.TranscriptHashes
import Harness.CryptoBasics
import Harness.Welcome

open Harness.Crypto in
def main (args : List String) : IO UInt32 := do
  let dir := args.headD "../../../test_vectors"
  let sel : Option (List String) := (args.drop 1).head?.map (·.splitOn ",")
  let wanted (n : String) := sel.all (·.contains n)
  let mut ok := true
  let crypto : HarnessCrypto := ⟨⟩
  if wanted "tree-math" then
    ok := (← Harness.timed "tree-math (time)" (
      Harness.TreeMath.main s!"{dir}/tree-math.json")) && ok
  if wanted "deserialization" then
    ok := (← Harness.timed "deserialization (time)" (
      Harness.Deserialization.main s!"{dir}/deserialization.json")) && ok
  if wanted "messages" then
    ok := (← Harness.timed "messages (time)" (
      Harness.Messages.main s!"{dir}/messages.json")) && ok
  if wanted "secret-tree" then
    ok := (← Harness.timed "secret-tree (time)" (
      Harness.SecretTree.main cryptoProvider crypto s!"{dir}/secret-tree.json")) && ok
  if wanted "key-schedule" then
    ok := (← Harness.timed "key-schedule (time)" (
      Harness.KeySchedule.main cryptoProvider crypto s!"{dir}/key-schedule.json")) && ok
  if wanted "psk_secret" then
    ok := (← Harness.timed "psk_secret (time)" (
      Harness.PskSecret.main cryptoProvider randProvider crypto crypto
      s!"{dir}/psk_secret.json")) && ok
  if wanted "transcript-hashes" then
    ok := (← Harness.timed "transcript-hashes (time)" (
      Harness.TranscriptHashes.main cryptoProvider crypto s!"{dir}/transcript-hashes.json")) && ok
  if wanted "crypto-basics" then
    ok := (← Harness.timed "crypto-basics (time)" (
      Harness.CryptoBasics.main cryptoProvider crypto s!"{dir}/crypto-basics.json")) && ok
  if wanted "welcome" then
    ok := (← Harness.timed "welcome (time)" (
      Harness.Welcome.main cryptoProvider crypto s!"{dir}/welcome.json")) && ok
  pure (if ok then 0 else 1)
