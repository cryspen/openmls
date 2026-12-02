/- closure methods (call_mut / call_once) of Capabilities and LeafNode. -/
import OpenmlsFull.Extraction.Specs
import OpenmlsFull.Verification.Std
import OpenmlsFull.Verification.Gen.Trivial
import OpenmlsFull.Assumptions.TrustBase
import OpenmlsFull.Verification.PanicFreedom.DataClone
import OpenmlsFull.Verification.PanicFreedom.DataSimple
import OpenmlsFull.Verification.PanicFreedom.DataExt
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

@[spec] theorem treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionExtensionType.call_mut.pf
  {T0 : Type _}
  {Clause0_Error : Type _}
  (extensionsExtensionValidatorInst : extensions.ExtensionValidator T0 Clause0_Error)
  (c : treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure T0 Clause0_Error)
  (tupled_args : extensions.Extension) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionExtensionType.call_mut extensionsExtensionValidatorInst c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionExtensionType.call_mut; hax_mvcgen

@[spec] theorem treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ExtensionExtensionType.call_once.pf
  {T0 : Type _}
  {Clause0_Error : Type _}
  (extensionsExtensionValidatorInst : extensions.ExtensionValidator T0 Clause0_Error)
  (c : treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure T0 Clause0_Error)
  (e : extensions.Extension) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ExtensionExtensionType.call_once extensionsExtensionValidatorInst c e
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ExtensionExtensionType.call_once; hax_mvcgen

@[spec] theorem treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionTypeBool.call_mut.pf
  {T0 : Type _}
  {Clause0_Error : Type _}
  (extensionsExtensionValidatorInst : extensions.ExtensionValidator T0 Clause0_Error)
  (c : treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure_1 T0 Clause0_Error)
  (tupled_args : extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionTypeBool.call_mut extensionsExtensionValidatorInst c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionTypeBool.call_mut; hax_mvcgen

@[spec] theorem treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0ExtensionTypeBool.call_once.pf
  {T0 : Type _}
  {Clause0_Error : Type _}
  (extensionsExtensionValidatorInst : extensions.ExtensionValidator T0 Clause0_Error)
  (c : treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure_1 T0 Clause0_Error)
  (et : extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0ExtensionTypeBool.call_once extensionsExtensionValidatorInst c et
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0ExtensionTypeBool.call_once; hax_mvcgen

@[spec] theorem treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure_2.Insts.CoreOpsFunctionFnMutTupleExtensionTypeBool.call_mut.pf
  {T0 : Type _}
  {Clause0_Error : Type _}
  (extensionsExtensionValidatorInst : extensions.ExtensionValidator T0 Clause0_Error)
  (c : treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure_2 T0 Clause0_Error)
  (tupled_args : extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure_2.Insts.CoreOpsFunctionFnMutTupleExtensionTypeBool.call_mut extensionsExtensionValidatorInst c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure_2.Insts.CoreOpsFunctionFnMutTupleExtensionTypeBool.call_mut; hax_mvcgen
  exact ⟨blanket_borrow_total _, ExtensionType.eqTotal⟩

@[spec] theorem treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure_2.Insts.CoreOpsFunctionFnOnceTupleExtensionTypeBool.call_once.pf
  {T0 : Type _}
  {Clause0_Error : Type _}
  (extensionsExtensionValidatorInst : extensions.ExtensionValidator T0 Clause0_Error)
  (c : treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure_2 T0 Clause0_Error)
  (et : extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure_2.Insts.CoreOpsFunctionFnOnceTupleExtensionTypeBool.call_once extensionsExtensionValidatorInst c et
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure_2.Insts.CoreOpsFunctionFnOnceTupleExtensionTypeBool.call_once; hax_mvcgen

@[spec] theorem treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ExtensionTypeBool.call_once.pf
  (c : treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure)
  (et : extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ExtensionTypeBool.call_once c et
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ExtensionTypeBool.call_once; hax_mvcgen

@[spec] theorem treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0CredentialTypeBool.call_mut.pf
  (c : treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure_2)
  (tupled_args : credentials.CredentialType) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0CredentialTypeBool.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0CredentialTypeBool.call_mut; hax_mvcgen
  exact ⟨blanket_borrow_total _, CredentialType.eqTotal⟩

@[spec] theorem treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared0CredentialTypeBool.call_once.pf
  (c : treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure_2)
  (ct : credentials.CredentialType) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared0CredentialTypeBool.call_once c ct
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared0CredentialTypeBool.call_once; hax_mvcgen

@[spec] theorem treesync.node.leaf_node.LeafNode.check_extension_support.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared0ExtensionTypeBool.call_mut.pf
  (c : treesync.node.leaf_node.LeafNode.check_extension_support.closure)
  (tupled_args : extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.LeafNode.check_extension_support.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared0ExtensionTypeBool.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.LeafNode.check_extension_support.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared0ExtensionTypeBool.call_mut; hax_mvcgen

@[spec] theorem treesync.node.leaf_node.LeafNode.check_extension_support.closure.Insts.CoreOpsFunctionFnOnceTupleShared1Shared0ExtensionTypeBool.call_once.pf
  (c : treesync.node.leaf_node.LeafNode.check_extension_support.closure)
  (et : extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.LeafNode.check_extension_support.closure.Insts.CoreOpsFunctionFnOnceTupleShared1Shared0ExtensionTypeBool.call_once c et
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.LeafNode.check_extension_support.closure.Insts.CoreOpsFunctionFnOnceTupleShared1Shared0ExtensionTypeBool.call_once; hax_mvcgen

@[spec] theorem treesync.node.leaf_node.LeafNode.check_extension_support.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared0ExtensionTypeBool.call_mut.pf
  (c : treesync.node.leaf_node.LeafNode.check_extension_support.closure_1)
  (tupled_args : extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.LeafNode.check_extension_support.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared0ExtensionTypeBool.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.LeafNode.check_extension_support.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared0ExtensionTypeBool.call_mut; hax_mvcgen
  exact ⟨blanket_borrow_total _, ExtensionType.eqTotal⟩

@[spec] theorem treesync.node.leaf_node.LeafNode.check_extension_support.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2Shared0ExtensionTypeBool.call_once.pf
  (c : treesync.node.leaf_node.LeafNode.check_extension_support.closure_1)
  (et : extensions.ExtensionType) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.LeafNode.check_extension_support.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2Shared0ExtensionTypeBool.call_once c et
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.LeafNode.check_extension_support.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2Shared0ExtensionTypeBool.call_once; hax_mvcgen

@[spec] theorem treesync.node.leaf_node.LeafNodePayload.validate_locally.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared0ExtensionBool.call_mut.pf
  (c : treesync.node.leaf_node.LeafNodePayload.validate_locally.closure)
  (tupled_args : extensions.Extension) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.LeafNodePayload.validate_locally.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared0ExtensionBool.call_mut c tupled_args
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.LeafNodePayload.validate_locally.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared0ExtensionBool.call_mut; hax_mvcgen

@[spec] theorem treesync.node.leaf_node.LeafNodePayload.validate_locally.closure.Insts.CoreOpsFunctionFnOnceTupleShared1Shared0ExtensionBool.call_once.pf
  (c : treesync.node.leaf_node.LeafNodePayload.validate_locally.closure)
  (e : extensions.Extension) :
  ⦃ ⌜ True ⌝ ⦄
  treesync.node.leaf_node.LeafNodePayload.validate_locally.closure.Insts.CoreOpsFunctionFnOnceTupleShared1Shared0ExtensionBool.call_once c e
  ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
  unfold treesync.node.leaf_node.LeafNodePayload.validate_locally.closure.Insts.CoreOpsFunctionFnOnceTupleShared1Shared0ExtensionBool.call_once; hax_mvcgen


/-! ### The `call_mut` of the iterator closures return, leaving the closure state unchanged
(`TotalOn`, the hypothesis of the iterator specs of `Std/`). -/

theorem ce_closure_total {T0 Clause0_Error : Type _} (inst : extensions.ExtensionValidator T0 Clause0_Error)
    (c : treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure T0 Clause0_Error) (x : extensions.Extension) :
    ∃ y, treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionExtensionType.call_mut inst c x = ok (y, c) := by
  obtain ⟨t, ht⟩ := ok_of_pf (extensions.Extension.extension_type.pf x)
  exact ⟨t, by simp [treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionExtensionType.call_mut, ht]⟩

theorem ce_closure1_total {T0 Clause0_Error : Type _} (inst : extensions.ExtensionValidator T0 Clause0_Error)
    (c : treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure_1 T0 Clause0_Error) (x : extensions.ExtensionType) :
    ∃ y, treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionTypeBool.call_mut inst c x = ok (y, c) := by
  obtain ⟨b, hb⟩ := ok_of_pf (extensions.ExtensionType.is_default.pf x)
  exact ⟨decide (¬ b = true), by simp [treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionTypeBool.call_mut, hb]⟩

theorem hashSet_contains_et_total (c : std.collections.hash.set.HashSet extensions.ExtensionType
      std.hash.random.RandomState alloc.alloc.Global) (x : extensions.ExtensionType) :
    ∃ b, std.collections.hash.set.HashSet.contains
      extensions.ExtensionType.Insts.CoreCmpEq
      extensions.ExtensionType.Insts.CoreHashHash
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
      (core.borrow.Borrow.Blanket extensions.ExtensionType)
      extensions.ExtensionType.Insts.CoreHashHash
      extensions.ExtensionType.Insts.CoreCmpEq c x = ok b := by
  have h : ⦃ ⌜ True ⌝ ⦄ std.collections.hash.set.HashSet.contains
      extensions.ExtensionType.Insts.CoreCmpEq
      extensions.ExtensionType.Insts.CoreHashHash
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
      (core.borrow.Borrow.Blanket extensions.ExtensionType)
      extensions.ExtensionType.Insts.CoreHashHash
      extensions.ExtensionType.Insts.CoreCmpEq c x ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
    hax_mvcgen
    exact ⟨blanket_borrow_total _, ExtensionType.eqTotal⟩
  exact ok_of_pf h

theorem ce_closure2_total {T0 Clause0_Error : Type _} (inst : extensions.ExtensionValidator T0 Clause0_Error)
    (c : treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure_2 T0 Clause0_Error) (x : extensions.ExtensionType) :
    ∃ y, treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure_2.Insts.CoreOpsFunctionFnMutTupleExtensionTypeBool.call_mut inst c x = ok (y, c) := by
  obtain ⟨b, hb⟩ := hashSet_contains_et_total c x
  exact ⟨b, by simp [treesync.node.leaf_node.capabilities.Capabilities.contains_extensions.closure_2.Insts.CoreOpsFunctionFnMutTupleExtensionTypeBool.call_mut, hb]⟩

theorem ces_closure_total (c : treesync.node.leaf_node.LeafNode.check_extension_support.closure) (x : extensions.ExtensionType) :
    ∃ y, treesync.node.leaf_node.LeafNode.check_extension_support.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared0ExtensionTypeBool.call_mut c x = ok (y, c) := by
  obtain ⟨b, hb⟩ := ok_of_pf (extensions.ExtensionType.is_default.pf x)
  exact ⟨decide (¬ b = true), by simp [treesync.node.leaf_node.LeafNode.check_extension_support.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared0ExtensionTypeBool.call_mut, hb]⟩

theorem ces_closure1_total (c : treesync.node.leaf_node.LeafNode.check_extension_support.closure_1) (x : extensions.ExtensionType) :
    ∃ y, treesync.node.leaf_node.LeafNode.check_extension_support.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared0ExtensionTypeBool.call_mut c x = ok (y, c) := by
  obtain ⟨b, hb⟩ := hashSet_contains_et_total c x
  exact ⟨decide (¬ b = true), by simp [treesync.node.leaf_node.LeafNode.check_extension_support.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared0ExtensionTypeBool.call_mut, hb]⟩

theorem vl_closure_total (c : treesync.node.leaf_node.LeafNodePayload.validate_locally.closure) (x : extensions.Extension) :
    ∃ y, treesync.node.leaf_node.LeafNodePayload.validate_locally.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared0ExtensionBool.call_mut c x = ok (y, c) := by
  obtain ⟨t, ht⟩ := ok_of_pf (extensions.Extension.extension_type.pf x)
  obtain ⟨b, hb⟩ := ok_of_pf (extensions.ExtensionType.is_valid_in_leaf_node.pf t)
  exact ⟨decide (¬ b = true), by simp [treesync.node.leaf_node.LeafNodePayload.validate_locally.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared0ExtensionBool.call_mut, ht, hb]⟩


theorem hashSet_contains_ct_total (c : std.collections.hash.set.HashSet credentials.CredentialType
      std.hash.random.RandomState alloc.alloc.Global) (x : credentials.CredentialType) :
    ∃ b, std.collections.hash.set.HashSet.contains
      credentials.CredentialType.Insts.CoreCmpEq
      credentials.CredentialType.Insts.CoreHashHash
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
      (core.borrow.Borrow.Blanket credentials.CredentialType)
      credentials.CredentialType.Insts.CoreHashHash
      credentials.CredentialType.Insts.CoreCmpEq c x = ok b := by
  have h : ⦃ ⌜ True ⌝ ⦄ std.collections.hash.set.HashSet.contains
      credentials.CredentialType.Insts.CoreCmpEq
      credentials.CredentialType.Insts.CoreHashHash
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
      (core.borrow.Borrow.Blanket credentials.CredentialType)
      credentials.CredentialType.Insts.CoreHashHash
      credentials.CredentialType.Insts.CoreCmpEq c x ⦃ ⇓ _ => ⌜ True ⌝ ⦄ := by
    hax_mvcgen
    exact ⟨blanket_borrow_total _, CredentialType.eqTotal⟩
  exact ok_of_pf h

theorem src_closure_total (c : treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure) (x : extensions.ExtensionType) :
    ∃ y, treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionTypeBool.call_mut c x = ok (y, c) := by
  obtain ⟨d, hd⟩ := ok_of_pf (extensions.ExtensionType.is_default.pf x)
  cases d
  · obtain ⟨b, hb⟩ := hashSet_contains_et_total c x
    exact ⟨decide (¬ b = true), by simp [treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionTypeBool.call_mut, hd, hb]⟩
  · exact ⟨false, by simp [treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure.Insts.CoreOpsFunctionFnMutTupleShared0ExtensionTypeBool.call_mut, hd]⟩

theorem src_closure2_total (c : treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure_2) (x : credentials.CredentialType) :
    ∃ y, treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0CredentialTypeBool.call_mut c x = ok (y, c) := by
  obtain ⟨b, hb⟩ := hashSet_contains_ct_total c x
  exact ⟨decide (¬ b = true), by simp [treesync.node.leaf_node.capabilities.Capabilities.supports_required_capabilities.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0CredentialTypeBool.call_mut, hb]⟩

end openmls
