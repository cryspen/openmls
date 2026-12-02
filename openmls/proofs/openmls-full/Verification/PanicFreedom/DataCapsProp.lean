/- Capabilities.supports_required_capabilities (needs the ProposalType specs of `ProposalsProposals.lean`). -/
import OpenmlsFull.Extraction.Specs
import OpenmlsFull.Verification.Std
import OpenmlsFull.Verification.Gen.Trivial
import OpenmlsFull.Assumptions.TrustBase
import OpenmlsFull.Verification.PanicFreedom.DataClone
import OpenmlsFull.Verification.PanicFreedom.DataSimple
import OpenmlsFull.Verification.PanicFreedom.DataExt
import OpenmlsFull.Verification.PanicFreedom.ProposalsProposals
import OpenmlsFull.Verification.PanicFreedom.DataClosures
import OpenmlsFull.Verification.PanicFreedom.DataCaps
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.nameCheck false
set_option linter.deprecated.syntax false
set_option linter.ambiguousOpen false
set_option mvcgen.warning false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
namespace openmls

theorem ProposalType.eq_total : ∀ a b, ∃ r, messages.proposals.ProposalType.Insts.CoreCmpPartialEqProposalType.eq a b = ok r :=
  fun a b => ok_of_pf (messages.proposals.ProposalType.Insts.CoreCmpPartialEqProposalType.eq.pf a b)

theorem ProposalType.eqTotal : EqTotal messages.proposals.ProposalType.Insts.CoreCmpEq := ProposalType.eq_total

@[spec] theorem treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ProposalTypeBool.call_mut.pf
  (c : treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure_1)
  (tupled_args : messages.proposals.ProposalType) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ProposalTypeBool.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ProposalTypeBool.call_mut; hax_mvcgen
  exact ⟨blanket_borrow_total _, ProposalType.eqTotal⟩

@[spec] theorem treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0ProposalTypeBool.call_once.pf
  (c : treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure_1)
  (pt : messages.proposals.ProposalType) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0ProposalTypeBool.call_once c pt
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0ProposalTypeBool.call_once; hax_mvcgen

theorem hashSet_contains_pt_total (c : std.collections.hash.set.HashSet messages.proposals.ProposalType
      std.hash.random.RandomState alloc.alloc.Global) (x : messages.proposals.ProposalType) :
    ∃ b, std.collections.hash.set.HashSet.contains
      messages.proposals.ProposalType.Insts.CoreCmpEq
      messages.proposals.ProposalType.Insts.CoreHashHash
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
      (core.borrow.Borrow.Blanket messages.proposals.ProposalType)
      messages.proposals.ProposalType.Insts.CoreHashHash
      messages.proposals.ProposalType.Insts.CoreCmpEq c x = ok b := by
  have h : ⦃ ⌜ True ⌝ ⦄ std.collections.hash.set.HashSet.contains
      messages.proposals.ProposalType.Insts.CoreCmpEq
      messages.proposals.ProposalType.Insts.CoreHashHash
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
      (core.borrow.Borrow.Blanket messages.proposals.ProposalType)
      messages.proposals.ProposalType.Insts.CoreHashHash
      messages.proposals.ProposalType.Insts.CoreCmpEq c x ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
    hax_mvcgen
    exact ⟨blanket_borrow_total _, ProposalType.eqTotal⟩
  exact ok_of_pf h

theorem src_closure1_total (c : treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure_1) (x : messages.proposals.ProposalType) :
    ∃ y, treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ProposalTypeBool.call_mut c x = ok (y, c) := by
  obtain ⟨d, hd⟩ := ok_of_pf (messages.proposals.ProposalType.is_default.pf x)
  cases d
  · obtain ⟨b, hb⟩ := hashSet_contains_pt_total c x
    exact ⟨decide (¬ b = true), by simp [treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ProposalTypeBool.call_mut, hd, hb]⟩
  · exact ⟨false, by simp [treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ProposalTypeBool.call_mut, hd]⟩

@[spec] theorem treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.pf
  (self : treesync.node.leaf_node.capabilities.Capabilities)
  (required_capabilities : extensions.required_capabilities.RequiredCapabilitiesExtension) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities self required_capabilities
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities
  hax_mvcgen
  all_goals first
    | (refine ⟨ExtensionType.eqTotal, ?_⟩; exact yields_copied_slice _ _)
    | (refine ⟨ProposalType.eqTotal, ?_⟩; exact yields_copied_slice _ _)
    | (refine ⟨CredentialType.eqTotal, ?_⟩; exact yields_copied_slice _ _)
    | (refine ⟨_, yields_iter_of_val _ _ rfl, fun x _ => src_closure_total _ x⟩)
    | (refine ⟨_, yields_iter_of_val _ _ rfl, fun x _ => src_closure1_total _ x⟩)
    | (refine ⟨_, yields_iter_of_val _ _ rfl, fun x _ => src_closure2_total _ x⟩)
    | (simp_all [log.Level.rank, log.LevelFilter.rank])


end openmls
