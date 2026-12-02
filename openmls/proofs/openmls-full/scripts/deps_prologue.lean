/- Hand-written: core items that the Aeneas library defines but the hax core
   models do not (copied from Aeneas/Std/Core/Iter.lean). -/
@[rust_trait "core::iter::traits::collect::Extend"]
structure core.iter.traits.collect.Extend (Self : Type _) (A : Type _) where
  extend : forall {T : Type} {IntoIter : Type}
    (_ : core.iter.traits.collect.IntoIterator T A IntoIter), Self → T → RustM Self

/-- Trait-level spec structure of `Extend` (no obligations; referenced by the generated
    `ProofObligations.lean`). -/
structure core.iter.traits.collect.Extend.Lawful (Self : Type _) (A : Type _)
  (ExtendInst : core.iter.traits.collect.Extend Self A) : Prop where

