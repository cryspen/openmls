/- `Yields` of the iterator adapters used by openmls-full (CoreModels hax-lean v0.3.34), and the
consumers (`all, any, find, find_map, position, count, fold, collect`).

Adapters: `Map, Filter, FilterMap, Enumerate, Chain, Zip`. For each, the `.default` constructor
(`Iterator.map.default` ...) returns the adapter state (`*_default_eq`, `rfl`) and
`yields_*` says what the adapter state yields, from `Yields` of the underlying iterator and a
closure that is `PureOn` the yielded items. The `_total` variants take a closure that is only
known to return (no panic): the result then is existential.

Consumers are stated on the loop functions (`iter_all_loop`, ...) and on the `.default`
wrappers; each gives an equation `… = ok r` (so total correctness) with the functional
content. -/
import OpenmlsFull.Verification.Std.Iter
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option mvcgen.warning false
set_option linter.deprecated.syntax false
set_option linter.ambiguousOpen false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.style.longLine false
set_option maxHeartbeats 1000000
namespace openmls

/-! ## Constructors (`Iterator::map`, ... are the adapter structure literals) -/

theorem iterator_map_default_eq {I O F Item : Type _} (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item O) (it : I) (f : F) :
    core.iter.traits.iterator.Iterator.map.default iI fI it f = ok ⟨it, f⟩ := rfl

theorem iterator_filter_default_eq {I F Item : Type _} (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item Bool) (it : I) (f : F) :
    core.iter.traits.iterator.Iterator.filter.default iI fI it f = ok ⟨it, f⟩ := rfl

theorem iterator_filter_map_default_eq {I B F Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item (core.option.Option B)) (it : I) (f : F) :
    core.iter.traits.iterator.Iterator.filter_map.default iI fI it f = ok ⟨it, f⟩ := rfl

theorem iterator_enumerate_default_eq {I Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item) (it : I) :
    core.iter.traits.iterator.Iterator.enumerate.default iI it = ok ⟨it, 0#usize⟩ := rfl

theorem iterator_chain_default_eq {A U Item B : Type _}
    (iA : core.iter.traits.iterator.Iterator A Item)
    (iU : core.iter.traits.collect.IntoIterator U Item B) (a : A) (u : U) (b : B)
    (hb : iU.into_iter u = ok b) :
    core.iter.traits.iterator.Iterator.chain.default iA iU a u = ok ⟨some a, b⟩ := by
  simp [core.iter.traits.iterator.Iterator.chain.default, hb, core.iter.adapters.chain.Chain.new]

theorem iterator_zip_default_eq {A U IA B IB : Type _}
    (iA : core.iter.traits.iterator.Iterator A IA)
    (iU : core.iter.traits.collect.IntoIterator U B IB) (a : A) (u : U) (b : IB)
    (hb : iU.into_iter u = ok b) :
    core.iter.traits.iterator.Iterator.zip.default iA iU a u = ok ⟨a, b⟩ := by
  simp [core.iter.traits.iterator.Iterator.zip.default, hb, core.iter.adapters.zip.Zip.new]

@[spec] theorem iterator_map_default_spec {I O F Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item O) (it : I) (f : F) :
    ⦃ ⌜ True ⌝ ⦄ core.iter.traits.iterator.Iterator.map.default iI fI it f
    ⦃ ⇓ m => ⌜ m = ⟨it, f⟩ ⌝ ⦄ :=
  Aeneas.Std.triple_iff_exists_ok.mpr ⟨_, iterator_map_default_eq iI fI it f, rfl⟩

@[spec] theorem iterator_filter_default_spec {I F Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item Bool) (it : I) (f : F) :
    ⦃ ⌜ True ⌝ ⦄ core.iter.traits.iterator.Iterator.filter.default iI fI it f
    ⦃ ⇓ m => ⌜ m = ⟨it, f⟩ ⌝ ⦄ :=
  Aeneas.Std.triple_iff_exists_ok.mpr ⟨_, iterator_filter_default_eq iI fI it f, rfl⟩

@[spec] theorem iterator_filter_map_default_spec {I B F Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item (core.option.Option B)) (it : I) (f : F) :
    ⦃ ⌜ True ⌝ ⦄ core.iter.traits.iterator.Iterator.filter_map.default iI fI it f
    ⦃ ⇓ m => ⌜ m = ⟨it, f⟩ ⌝ ⦄ :=
  Aeneas.Std.triple_iff_exists_ok.mpr ⟨_, iterator_filter_map_default_eq iI fI it f, rfl⟩

@[spec] theorem iterator_enumerate_default_spec {I Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item) (it : I) :
    ⦃ ⌜ True ⌝ ⦄ core.iter.traits.iterator.Iterator.enumerate.default iI it
    ⦃ ⇓ m => ⌜ m = ⟨it, 0#usize⟩ ⌝ ⦄ :=
  Aeneas.Std.triple_iff_exists_ok.mpr ⟨_, iterator_enumerate_default_eq iI it, rfl⟩

/-! ## `Map` -/

theorem yields_map {I O F Item : Type _} (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item O) (f : F) (g : Item → O) :
    ∀ (l : List Item) (it : I), Yields iI it l → PureOn fI f g l →
      Yields (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator iI fI)
        ⟨it, f⟩ (l.map g) := by
  intro l
  induction l with
  | nil =>
    intro it ⟨it', h⟩ _
    exact ⟨⟨it', f⟩, by simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next, h]⟩
  | cons x xs ih =>
    intro it ⟨it', h, hy⟩ hf
    obtain ⟨hfx, hfxs⟩ := hf.cons
    exact ⟨⟨it', f⟩, by simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      h, hfx], ih _ hy hfxs⟩

/-- `Map` with a closure that is only known to return: some mapped list, of the same length. -/
theorem yields_map_total {I O F Item : Type _} [Nonempty O]
    (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item O) (f : F)
    (l : List Item) (it : I) (hy : Yields iI it l) (hf : TotalOn fI f l) :
    ∃ l' : List O, l'.length = l.length ∧
      Yields (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator iI fI) ⟨it, f⟩ l' := by
  obtain ⟨g, hg⟩ := hf.exists_pure
  exact ⟨l.map g, by simp, yields_map iI fI f g l it hy hg⟩

/-! ## `FilterMap` -/

theorem yields_filterMap {I B F Item : Type _} (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item (core.option.Option B)) (f : F) (g : Item → Option B) :
    ∀ (l : List Item) (it : I), Yields iI it l → PureOn fI f g l →
      Yields (core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator iI fI)
        ⟨it, f⟩ (l.filterMap g) := by
  intro l
  induction l with
  | nil =>
    intro it ⟨it', h⟩ _
    refine ⟨⟨it', f⟩, ?_⟩
    simp [core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next,
      core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next_loop]
    rw [loop.eq_1]
    simp [core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next_loop.body, h]
  | cons x xs ih =>
    intro it ⟨it', h, hy⟩ hf
    obtain ⟨hfx, hfxs⟩ := hf.cons
    simp only [List.filterMap_cons]
    cases hgx : g x with
    | none =>
      have hskip : core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next
          iI fI ⟨it, f⟩ =
          core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next
            iI fI ⟨it', f⟩ := by
        simp only [core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next,
          core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next_loop]
        conv_lhs => rw [loop.eq_1]
        simp [core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next_loop.body,
          h, hfx, hgx]
      exact (yields_congr_next _ _ _ hskip _).2 (ih it' hy hfxs)
    | some y =>
      refine ⟨⟨it', f⟩, ?_, ih it' hy hfxs⟩
      simp only [core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next,
        core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next_loop]
      rw [loop.eq_1]
      simp [core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next_loop.body,
        h, hfx, hgx]

theorem yields_filterMap_total {I B F Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item (core.option.Option B)) (f : F)
    (l : List Item) (it : I) (hy : Yields iI it l) (hf : TotalOn fI f l) :
    ∃ l' : List B, l'.length ≤ l.length ∧
      Yields (core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator iI fI)
        ⟨it, f⟩ l' := by
  obtain ⟨g, hg⟩ := hf.exists_pure
  exact ⟨l.filterMap g, List.length_filterMap_le _ _, yields_filterMap iI fI f g l it hy hg⟩

/-! ## `Filter` -/

theorem yields_filter {I F Item : Type _} (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item Bool) (f : F) (g : Item → Bool) :
    ∀ (l : List Item) (it : I), Yields iI it l → PureOn fI f g l →
      Yields (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator iI fI)
        ⟨it, f⟩ (l.filter g) := by
  intro l
  induction l with
  | nil =>
    intro it ⟨it', h⟩ _
    refine ⟨⟨it', f⟩, ?_⟩
    simp [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next,
      core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next_loop]
    rw [loop.eq_1]
    simp [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next_loop.body, h]
  | cons x xs ih =>
    intro it ⟨it', h, hy⟩ hf
    obtain ⟨hfx, hfxs⟩ := hf.cons
    simp only [List.filter_cons]
    cases hgx : g x with
    | false =>
      have hskip : core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next
          iI fI ⟨it, f⟩ =
          core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next
            iI fI ⟨it', f⟩ := by
        simp only [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next,
          core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next_loop]
        conv_lhs => rw [loop.eq_1]
        simp [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next_loop.body,
          h, hfx, hgx]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (yields_congr_next _ _ _ hskip _).2 (ih it' hy hfxs)
    | true =>
      simp only [↓reduceIte]
      refine ⟨⟨it', f⟩, ?_, ih it' hy hfxs⟩
      simp only [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next,
        core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next_loop]
      rw [loop.eq_1]
      simp [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next_loop.body,
        h, hfx, hgx]

theorem yields_filter_total {I F Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item Bool) (f : F)
    (l : List Item) (it : I) (hy : Yields iI it l) (hf : TotalOn fI f l) :
    ∃ l' : List Item, l'.length ≤ l.length ∧
      Yields (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator iI fI)
        ⟨it, f⟩ l' := by
  obtain ⟨g, hg⟩ := hf.exists_pure
  exact ⟨l.filter g, List.length_filter_le _ _, yields_filter iI fI f g l it hy hg⟩

/-! ## `Chain` -/

theorem yields_chain_none {B Item : Type _} {A : Type _}
    (iA : core.iter.traits.iterator.Iterator A Item) (iB : core.iter.traits.iterator.Iterator B Item) :
    ∀ (lb : List Item) (b : B), Yields iB b lb →
      Yields (core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator iA iB)
        ⟨none, b⟩ lb := by
  intro lb
  induction lb with
  | nil =>
    intro b ⟨b', h⟩
    exact ⟨⟨none, b'⟩, by simp [core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next, h]⟩
  | cons y ys ih =>
    intro b ⟨b', h, hy⟩
    exact ⟨⟨none, b'⟩, by simp [core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next, h],
      ih b' hy⟩

theorem yields_chain {A B Item : Type _} (iA : core.iter.traits.iterator.Iterator A Item)
    (iB : core.iter.traits.iterator.Iterator B Item) (b : B) (lb : List Item)
    (hb : Yields iB b lb) :
    ∀ (la : List Item) (a : A), Yields iA a la →
      Yields (core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator iA iB)
        ⟨some a, b⟩ (la ++ lb) := by
  intro la
  induction la with
  | nil =>
    intro a ⟨a', h⟩
    cases lb with
    | nil =>
      obtain ⟨b', hb'⟩ := hb
      exact ⟨⟨none, b'⟩, by simp [core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next, h, hb']⟩
    | cons y ys =>
      obtain ⟨b', hb', hys⟩ := hb
      exact ⟨⟨none, b'⟩, by simp [core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next, h, hb'],
        yields_chain_none iA iB ys b' hys⟩
  | cons x xs ih =>
    intro a ⟨a', h, hy⟩
    exact ⟨⟨some a', b⟩, by simp [core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next, h],
      ih a' hy⟩

/-! ## `Zip` -/

theorem yields_zip {A B IA IB : Type _} (iA : core.iter.traits.iterator.Iterator IA A)
    (iB : core.iter.traits.iterator.Iterator IB B) :
    ∀ (la : List A) (lb : List B) (a : IA) (b : IB), Yields iA a la → Yields iB b lb →
      Yields (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair iA iB)
        ⟨a, b⟩ (la.zip lb) := by
  intro la
  induction la with
  | nil =>
    intro lb a b ⟨a', h⟩ _
    exact ⟨⟨a', b⟩, by simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next, h]⟩
  | cons x xs ih =>
    intro lb a b ⟨a', h, hy⟩ hb
    cases lb with
    | nil =>
      obtain ⟨b', hb'⟩ := hb
      exact ⟨⟨a', b'⟩, by simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next, h, hb']⟩
    | cons y ys =>
      obtain ⟨b', hb', hys⟩ := hb
      exact ⟨⟨a', b'⟩, by simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next, h, hb'],
        ih ys a' b' hy hys⟩

/-! ## `Enumerate` -/

/-- The `Usize` with value `n mod 2^64`. -/
def usz (n : Nat) : Std.Usize := ⟨BitVec.ofNat _ n⟩

theorem usz_val {n : Nat} (h : n ≤ Usize.max) : (usz n).val = n := by
  have h3 : Usize.max = 2 ^ System.Platform.numBits - 1 := by
    simp [Usize.max, Usize.numBits]
  have : 0 < 2 ^ System.Platform.numBits := by positivity
  have h2 : n < 2 ^ System.Platform.numBits := by omega
  show (BitVec.ofNat System.Platform.numBits n).toNat = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]

theorem usz_val_self (c : Std.Usize) : usz c.val = c := by
  apply UScalar.eq_of_val_eq
  rw [usz_val (by scalar_tac)]

theorem usize_add_one_ok (c : Std.Usize) (h : c.val + 1 ≤ Usize.max) :
    ∃ c', c + 1#usize = ok c' ∧ c'.val = c.val + 1 := by
  have hs := UScalar.add_bv_spec (x := c) (y := 1#usize) (by scalar_tac)
  generalize c + 1#usize = m at hs ⊢
  cases m with
  | ret a => simp at hs; exact ⟨a, rfl, by simpa using hs.1⟩
  | vis i k => cases i; simp at hs
  | div => simp at hs

theorem u32_add_one_ok (c : Std.U32) (h : c.val + 1 ≤ U32.max) :
    ∃ c', c + 1#u32 = ok c' ∧ c'.val = c.val + 1 := by
  have hs := UScalar.add_bv_spec (x := c) (y := 1#u32) (by scalar_tac)
  generalize c + 1#u32 = m at hs ⊢
  cases m with
  | ret a => simp at hs; exact ⟨a, rfl, by simpa using hs.1⟩
  | vis i k => cases i; simp at hs
  | div => simp at hs

/-- The items `(n, x), (n+1, x'), ...` yielded by `Enumerate` from the count `n`. -/
def enumFromU {A : Type _} : Nat → List A → List (Std.Usize × A)
  | _, [] => []
  | n, x :: xs => (usz n, x) :: enumFromU (n + 1) xs

theorem enumFromU_length {A : Type _} (n : Nat) (l : List A) : (enumFromU n l).length = l.length := by
  induction l generalizing n with
  | nil => rfl
  | cons x xs ih => simp [enumFromU, ih]

theorem yields_enumerate {I Item : Type _} (iI : core.iter.traits.iterator.Iterator I Item) :
    ∀ (l : List Item) (it : I) (c : Std.Usize), c.val + l.length ≤ Usize.max → Yields iI it l →
      Yields (core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item iI)
        ⟨it, c⟩ (enumFromU c.val l) := by
  intro l
  induction l with
  | nil =>
    intro it c _ ⟨it', h⟩
    exact ⟨⟨it', c⟩, by simp [core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next, h]⟩
  | cons x xs ih =>
    intro it c hc ⟨it', h, hy⟩
    simp only [List.length_cons] at hc
    obtain ⟨c', hc', hcv⟩ := usize_add_one_ok c (by omega)
    refine ⟨⟨it', c'⟩, ?_, ?_⟩
    · simp [core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next,
        h, hc', usz_val_self]
    · have := ih it' c' (by omega) hy
      rw [hcv] at this
      simpa [enumFromU] using this

/-! ## Consumers: `all`, `any`, `find`, `find_map`, `position`, `count`, `fold`

Loop lemmas by induction on the yielded list, then the `.default` wrappers. -/

theorem iter_all_loop_yields {I F Item : Type _} (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item Bool) (g : Item → Bool) :
    ∀ (l : List Item) (it : I) (f : F), Yields iI it l → PureOn fI f g l →
      ∃ it', core.iter.traits.iterator.iter_all_loop iI fI it f =
        ok (decide (∀ x ∈ l, g x = true), it') := by
  intro l
  induction l with
  | nil =>
    intro it f ⟨it', h⟩ _
    refine ⟨it', ?_⟩
    unfold core.iter.traits.iterator.iter_all_loop
    rw [loop.eq_1]
    simp [core.iter.traits.iterator.iter_all_loop.body, h]
  | cons x xs ih =>
    intro it f ⟨it', h, hy⟩ hf
    obtain ⟨hfx, hfxs⟩ := hf.cons
    cases hgx : g x
    · refine ⟨it', ?_⟩
      unfold core.iter.traits.iterator.iter_all_loop
      rw [loop.eq_1]
      simp [core.iter.traits.iterator.iter_all_loop.body, h, hfx, hgx]
    · obtain ⟨it'', h''⟩ := ih it' f hy hfxs
      refine ⟨it'', ?_⟩
      have hb : core.iter.traits.iterator.iter_all_loop.body iI fI it f = ok (cont (it', f)) := by
        simp [core.iter.traits.iterator.iter_all_loop.body, h, hfx, hgx]
      unfold core.iter.traits.iterator.iter_all_loop at h'' ⊢
      rw [loop.eq_1]
      simp only [hb, bind_ok]
      simpa [hgx] using h''


theorem iter_any_loop_yields {I F Item : Type _} (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item Bool) (g : Item → Bool) :
    ∀ (l : List Item) (it : I) (f : F), Yields iI it l → PureOn fI f g l →
      ∃ it', core.iter.traits.iterator.iter_any_loop iI fI it f =
        ok (decide (∃ x ∈ l, g x = true), it') := by
  intro l
  induction l with
  | nil =>
    intro it f ⟨it', h⟩ _
    refine ⟨it', ?_⟩
    unfold core.iter.traits.iterator.iter_any_loop
    rw [loop.eq_1]
    simp [core.iter.traits.iterator.iter_any_loop.body, h]
  | cons x xs ih =>
    intro it f ⟨it', h, hy⟩ hf
    obtain ⟨hfx, hfxs⟩ := hf.cons
    cases hgx : g x
    · obtain ⟨it'', h''⟩ := ih it' f hy hfxs
      refine ⟨it'', ?_⟩
      have hb : core.iter.traits.iterator.iter_any_loop.body iI fI it f = ok (cont (it', f)) := by
        simp [core.iter.traits.iterator.iter_any_loop.body, h, hfx, hgx]
      unfold core.iter.traits.iterator.iter_any_loop at h'' ⊢
      rw [loop.eq_1]
      simp only [hb, bind_ok]
      simpa [hgx] using h''

    · refine ⟨it', ?_⟩
      unfold core.iter.traits.iterator.iter_any_loop
      rw [loop.eq_1]
      simp [core.iter.traits.iterator.iter_any_loop.body, h, hfx, hgx]

theorem iter_find_loop_yields {I F Item : Type _} (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item Bool) (g : Item → Bool) :
    ∀ (l : List Item) (it : I) (f : F), Yields iI it l → PureOn fI f g l →
      ∃ it', core.iter.traits.iterator.iter_find_loop iI fI it f = ok (l.find? g, it') := by
  intro l
  induction l with
  | nil =>
    intro it f ⟨it', h⟩ _
    refine ⟨it', ?_⟩
    unfold core.iter.traits.iterator.iter_find_loop
    rw [loop.eq_1]
    simp [core.iter.traits.iterator.iter_find_loop.body, h]
  | cons x xs ih =>
    intro it f ⟨it', h, hy⟩ hf
    obtain ⟨hfx, hfxs⟩ := hf.cons
    cases hgx : g x
    · obtain ⟨it'', h''⟩ := ih it' f hy hfxs
      refine ⟨it'', ?_⟩
      have hb : core.iter.traits.iterator.iter_find_loop.body iI fI it f = ok (cont (it', f)) := by
        simp [core.iter.traits.iterator.iter_find_loop.body, h, hfx, hgx]
      unfold core.iter.traits.iterator.iter_find_loop at h'' ⊢
      rw [loop.eq_1]
      simp only [hb, bind_ok]
      simpa [List.find?_cons, hgx] using h''

    · refine ⟨it', ?_⟩
      unfold core.iter.traits.iterator.iter_find_loop
      rw [loop.eq_1]
      simp [core.iter.traits.iterator.iter_find_loop.body, h, hfx, hgx, List.find?_cons]

theorem iter_find_map_loop_yields {I B F Item : Type _}
    (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item (core.option.Option B)) (g : Item → Option B) :
    ∀ (l : List Item) (it : I) (f : F), Yields iI it l → PureOn fI f g l →
      ∃ it', core.iter.traits.iterator.iter_find_map_loop iI fI it f =
        ok (l.findSome? g, it') := by
  intro l
  induction l with
  | nil =>
    intro it f ⟨it', h⟩ _
    refine ⟨it', ?_⟩
    unfold core.iter.traits.iterator.iter_find_map_loop
    rw [loop.eq_1]
    simp [core.iter.traits.iterator.iter_find_map_loop.body, h]
  | cons x xs ih =>
    intro it f ⟨it', h, hy⟩ hf
    obtain ⟨hfx, hfxs⟩ := hf.cons
    cases hgx : g x
    · obtain ⟨it'', h''⟩ := ih it' f hy hfxs
      refine ⟨it'', ?_⟩
      have hb : core.iter.traits.iterator.iter_find_map_loop.body iI fI it f = ok (cont (it', f)) := by
        simp [core.iter.traits.iterator.iter_find_map_loop.body, h, hfx, hgx]
      unfold core.iter.traits.iterator.iter_find_map_loop at h'' ⊢
      rw [loop.eq_1]
      simp only [hb, bind_ok]
      simpa [List.findSome?_cons, hgx] using h''

    · refine ⟨it', ?_⟩
      unfold core.iter.traits.iterator.iter_find_map_loop
      rw [loop.eq_1]
      simp [core.iter.traits.iterator.iter_find_map_loop.body, h, hfx, hgx, List.findSome?_cons]

theorem iter_count_loop_yields {I Item : Type _} (iI : core.iter.traits.iterator.Iterator I Item) :
    ∀ (l : List Item) (it : I) (n : Std.Usize), n.val + l.length ≤ Usize.max → Yields iI it l →
      ∃ r, core.iter.traits.iterator.iter_count_loop iI it n = ok r ∧ r.val = n.val + l.length := by
  intro l
  induction l with
  | nil =>
    intro it n _ ⟨it', h⟩
    refine ⟨n, ?_, by simp⟩
    unfold core.iter.traits.iterator.iter_count_loop
    rw [loop.eq_1]
    simp [core.iter.traits.iterator.iter_count_loop.body, h]
  | cons x xs ih =>
    intro it n hn ⟨it', h, hy⟩
    simp only [List.length_cons] at hn
    obtain ⟨n', hn', hnv⟩ := usize_add_one_ok n (by omega)
    obtain ⟨r, hr, hrv⟩ := ih it' n' (by omega) hy
    refine ⟨r, ?_, by simp [hrv, hnv]; omega⟩
    have hb : core.iter.traits.iterator.iter_count_loop.body iI it n = ok (cont (it', n')) := by
      simp [core.iter.traits.iterator.iter_count_loop.body, h, hn']
    unfold core.iter.traits.iterator.iter_count_loop at hr ⊢
    rw [loop.eq_1]
    simp only [hb, bind_ok]
    exact hr

theorem iter_position_loop_yields {I F Item : Type _} (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F Item Bool) (g : Item → Bool) :
    ∀ (l : List Item) (it : I) (f : F) (i : Std.Usize), i.val + l.length ≤ Usize.max →
      Yields iI it l → PureOn fI f g l →
      ∃ it', core.iter.traits.iterator.iter_position_loop iI fI it f i =
        ok ((l.findIdx? g).map (fun k => usz (i.val + k)), it') := by
  intro l
  induction l with
  | nil =>
    intro it f i _ ⟨it', h⟩ _
    refine ⟨it', ?_⟩
    unfold core.iter.traits.iterator.iter_position_loop
    rw [loop.eq_1]
    simp [core.iter.traits.iterator.iter_position_loop.body, h]
  | cons x xs ih =>
    intro it f i hi ⟨it', h, hy⟩ hf
    obtain ⟨hfx, hfxs⟩ := hf.cons
    simp only [List.length_cons] at hi
    cases hgx : g x
    · obtain ⟨i', hi', hiv⟩ := usize_add_one_ok i (by omega)
      obtain ⟨it'', h''⟩ := ih it' f i' (by omega) hy hfxs
      refine ⟨it'', ?_⟩
      have hb : core.iter.traits.iterator.iter_position_loop.body iI fI it f i =
          ok (cont (it', f, i')) := by
        simp [core.iter.traits.iterator.iter_position_loop.body, h, hfx, hgx, hi']
      unfold core.iter.traits.iterator.iter_position_loop at h'' ⊢
      rw [loop.eq_1]
      simp only [hb, bind_ok]
      rw [h'']
      simp [List.findIdx?_cons, hgx, Option.map_map, Function.comp_def, hiv, Nat.add_assoc,
        Nat.add_comm 1]
    · refine ⟨it', ?_⟩
      unfold core.iter.traits.iterator.iter_position_loop
      rw [loop.eq_1]
      simp [core.iter.traits.iterator.iter_position_loop.body, h, hfx, hgx, List.findIdx?_cons,
        usz_val_self]

theorem iter_fold_loop_yields {I B F Item : Type _} (iI : core.iter.traits.iterator.Iterator I Item)
    (fI : core.ops.function.FnMut F (B × Item) B) (h : B → Item → B) :
    ∀ (l : List Item) (it : I) (f : F) (acc : B), Yields iI it l →
      (∀ b, ∀ x ∈ l, fI.call_mut f (b, x) = ok (h b x, f)) →
      core.iter.traits.iterator.iter_fold_loop iI fI it f acc = ok (l.foldl h acc) := by
  intro l
  induction l with
  | nil =>
    intro it f acc ⟨it', hn⟩ _
    unfold core.iter.traits.iterator.iter_fold_loop
    rw [loop.eq_1]
    simp [core.iter.traits.iterator.iter_fold_loop.body, hn]
  | cons x xs ih =>
    intro it f acc ⟨it', hn, hy⟩ hf
    have hfx := hf acc x (by simp)
    have := ih it' f (h acc x) hy (fun b y hy' => hf b y (List.mem_cons_of_mem _ hy'))
    have hb : core.iter.traits.iterator.iter_fold_loop.body iI fI it f acc =
        ok (cont (it', f, h acc x)) := by
      simp [core.iter.traits.iterator.iter_fold_loop.body, hn, hfx]
    unfold core.iter.traits.iterator.iter_fold_loop at this ⊢
    rw [loop.eq_1]
    simp only [hb, bind_ok]
    exact this

end openmls
