/- `test_vectors/transcript-hashes.json`: same checks as the Rust
`group::tests_and_kats::kats::transcript_hashes::run_test_vector`:
 * `authenticated_content` decodes to a commit;
 * `confirmation_key.tag(confirmed_transcript_hash_after)` equals its confirmation tag;
 * `calculate_confirmed_transcript_hash(interim_transcript_hash_before)` equals
   `confirmed_transcript_hash_after`;
 * `calculate_interim_transcript_hash(confirmed_transcript_hash_after)` equals
   `interim_transcript_hash_after`.
The Rust runner converts the decoded `AuthenticatedContentIn` with the test-only
`From<AuthenticatedContentIn> for AuthenticatedContent` (not extracted). The driver
does the same field by field, for a commit without proposals and without path (what
all 300 vectors contain: checked by the driver, which fails on any other shape; the
conversion of proposals / update paths from their `…In` types is not re-implemented).
Ciphersuites the provider does not support are skipped (as in Rust). -/
import Harness.Common
import OpenmlsFull.Extraction.Funs
open Lean (Json)
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open openmls

namespace Harness.TranscriptHashes

def asRef := core.Slice.Insts.CoreConvertAsRefSlice Std.U8

/-- The test-only `AuthenticatedContent::from(AuthenticatedContentIn)`, for a commit without
proposals and path. -/
def toAuthenticatedContent (v : framing.mls_auth_content_in.AuthenticatedContentIn) :
    Except String framing.mls_auth_content.AuthenticatedContent := do
  let c := v.content
  match c.body with
  | .Commit commit =>
    unless commit.proposals.val.isEmpty do throw "commit with proposals: conversion not implemented"
    match commit.path with
    | .None =>
      let empty ← run (alloc.vec.Vec.new messages.proposals.ProposalOrRef)
      let body : framing.mls_content.FramedContentBody :=
        .Commit { proposals := empty, path := .None }
      pure { wire_format := v.wire_format
             content := { group_id := c.group_id, epoch := c.epoch, sender := c.sender,
                          authenticated_data := c.authenticated_data, body }
             auth := v.auth }
    | .Some _ => throw "commit with path: conversion not implemented"
  | _ => throw "not a commit"

def element {T : Type} (C : openmls_traits.crypto.OpenMlsCrypto T) (crypto : T)
    (cs : openmls_traits.types.Ciphersuite) (j : Json) : ExceptT String (StateM Nat) Unit := do
  let input ← lift' (sliceField j "authenticated_content")
  let acIn ← lift' (unwrapRes "AuthenticatedContentIn::tls_deserialize_exact"
    (tls_codec.Deserialize.tls_deserialize_exact.default
      framing.mls_auth_content_in.AuthenticatedContentIn.Insts.Tls_codecDeserialize asRef input))
  let ac ← lift' (toAuthenticatedContent acIn)
  modify (· + 1)  -- decodes to a commit
  let key : schedule.ConfirmationKey := { secret := ← lift' (secretField j "confirmation_key") }
  let confirmedAfter ← lift' (sliceField j "confirmed_transcript_hash_after")
  let tag ← lift' (unwrapRes "ConfirmationKey::tag"
    (schedule.ConfirmationKey.tag C key crypto cs confirmedAfter))
  let acTag ← lift' (run (framing.mls_auth_content.AuthenticatedContent.confirmation_tag ac))
  match acTag with
  | .None => throw "no confirmation tag"
  | .Some t =>
    let eq ← lift' (run (messages.ConfirmationTag.Insts.CoreCmpPartialEqConfirmationTag.eq tag t))
    if eq then modify (· + 1) else throw "confirmation tag mismatch"
  let cthInput ← lift' (match ← (run (framing.public_message.ConfirmedTranscriptHashInput.Insts.CoreConvertTryFromSharedAAuthenticatedContentSharedStaticStr.try_from ac)) with
    | .Ok x => pure x | .Err _ => throw "ConfirmedTranscriptHashInput::try_from: Err")
  let interimBefore ← lift' (sliceField j "interim_transcript_hash_before")
  let confirmed ← lift' (unwrapRes "calculate_confirmed_transcript_hash"
    (framing.public_message.ConfirmedTranscriptHashInput.calculate_confirmed_transcript_hash
      C cthInput crypto cs interimBefore))
  expectEq "confirmed_transcript_hash_after" (toNats confirmed) (← lift' (hexField j "confirmed_transcript_hash_after"))
  let interimInput ← lift' (run (framing.public_message.InterimTranscriptHashInput.Insts.CoreConvertFromSharedAConfirmationTag.from tag))
  let interim ← lift' (unwrapRes "calculate_interim_transcript_hash"
    (framing.public_message.InterimTranscriptHashInput.calculate_interim_transcript_hash
      C interimInput crypto cs confirmed))
  expectEq "interim_transcript_hash_after" (toNats interim) (← lift' (hexField j "interim_transcript_hash_after"))

def main {T : Type} (C : openmls_traits.crypto.OpenMlsCrypto T) (crypto : T) (path : String) :
    IO Bool := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let elems ← IO.ofExcept j.getArr?
  let mut o : Outcome := { label := "transcript-hashes" }
  let mut skippedSuites : List Nat := []
  for h : i in [0:elems.size] do
    traceElement "transcript-hashes" i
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

end Harness.TranscriptHashes
