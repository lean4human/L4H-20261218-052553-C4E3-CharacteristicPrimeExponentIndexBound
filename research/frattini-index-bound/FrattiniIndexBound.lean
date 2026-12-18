import Target
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.NoncommPiCoprod

namespace CharacteristicPrimeExponent

open scoped commutatorElement

theorem pow_prime_mem_frattini {G : Type*} [Group G] [Finite G] {p : ℕ}
    (prime : p.Prime) (group : IsPGroup p G) (x : G) : x ^ p ∈ frattini G := by
  let : Fact p.Prime := ⟨prime⟩
  let : Group.IsNilpotent G := group.isNilpotent
  change x ^ p ∈ ⨅ H : Subgroup G, ⨅ _ : IsCoatom H, H
  simp only [Subgroup.mem_iInf]
  intro H maximal
  let : H.Normal := Subgroup.NormalizerCondition.normal_of_coatom H Group.normalizerCondition_of_isNilpotent maximal
  have hindex : H.index = p := group.isCoatom_iff_index_eq_prime.mp maximal
  exact hindex ▸ H.pow_index_mem x

private theorem exponent_eq_of_prime_powers {G : Type*} [Group G] [Nontrivial G] {p : ℕ}
    (prime : p.Prime) (powers : ∀ x : G, x ^ p = 1) : Monoid.exponent G = p :=
  (prime.eq_one_or_self_of_dvd _ (Monoid.exponent_dvd_of_forall_pow_eq_one powers)).resolve_left
    (fun h => not_subsingleton G (Monoid.exp_eq_one_iff.mp h))

/-- The index of the Frattini subgroup bounds the required characteristic index. -/
theorem exists_characteristic_exponent_index_le_frattini {G : Type*} [Group G] [Finite G]
    {p : ℕ} (prime : p.Prime) (group : IsPGroup p G) (H : Subgroup G)
    (hExp : Monoid.exponent H = p) (hIndex : H.index = p) :
    ∃ K : Subgroup G, K.Characteristic ∧ Monoid.exponent K = p ∧
      K.index ≤ (frattini G).index := by
  by_cases trivial : frattini G = ⊥
  · let : Nontrivial H := not_subsingleton_iff_nontrivial.mp
      (fun h => prime.ne_one (hExp.symm.trans (Monoid.exp_eq_one_iff.mpr h)))
    let : Nontrivial G := H.subtype_injective.nontrivial
    have ambient : Monoid.exponent G = p := exponent_eq_of_prime_powers prime (fun x => by
      have h := pow_prime_mem_frattini prime group x
      rwa [trivial, Subgroup.mem_bot] at h)
    exact ⟨⊤, inferInstance, (Monoid.exponent_eq_of_mulEquiv Subgroup.topEquiv).trans ambient,
      Nat.le_of_dvd (show 0 < Nat.card (G ⧸ frattini G) from Nat.card_pos)
        (Subgroup.index_dvd_of_le (show frattini G ≤ ⊤ from le_top))⟩
  · let : Nontrivial (frattini G) := ((frattini G).nontrivial_iff_ne_bot).mpr trivial
    have inclusion : frattini G ≤ H := frattini_le_coatom
      (Subgroup.isCoatom_of_index_prime (hIndex.symm ▸ prime))
    have exponent : Monoid.exponent (frattini G) = p :=
      exponent_eq_of_prime_powers prime (fun x => by
        let f : frattini G →* H := Subgroup.inclusion inclusion
        apply Subgroup.inclusion_injective inclusion
        rw [map_pow, map_one, ← hExp]
        exact Monoid.pow_exponent_eq_one (f x))
    exact ⟨frattini G, inferInstance, exponent, le_rfl⟩

theorem commutator_mem_frattini {G : Type*} [Group G] [Finite G] {p : ℕ}
    (prime : p.Prime) (group : IsPGroup p G) (x y : G) : ⁅x, y⁆ ∈ frattini G := by
  let : Fact p.Prime := ⟨prime⟩
  let : Group.IsNilpotent G := group.isNilpotent
  change ⁅x, y⁆ ∈ ⨅ H : Subgroup G, ⨅ _ : IsCoatom H, H
  simp only [Subgroup.mem_iInf]
  intro H maximal
  let : H.Normal := Subgroup.NormalizerCondition.normal_of_coatom H
    Group.normalizerCondition_of_isNilpotent maximal
  have hindex : Nat.card (G ⧸ H) = p :=
    H.index_eq_card.symm.trans (group.isCoatom_iff_index_eq_prime.mp maximal)
  let : IsCyclic (G ⧸ H) := isCyclic_of_prime_card hindex
  let : IsMulCommutative (G ⧸ H) := IsCyclic.isMulCommutative
  apply (QuotientGroup.eq_one_iff ⁅x, y⁆).mp
  change QuotientGroup.mk' H ⁅x, y⁆ = 1
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm' _ _)

theorem frattini_index_le_pow_of_generators {G : Type*} [Group G] [Finite G]
    {p d : ℕ} (prime : p.Prime) (group : IsPGroup p G) (g : Fin d → G)
    (generates : Subgroup.closure (Set.range g) = ⊤) :
    (frattini G).index ≤ p ^ d := by
  let Q := G ⧸ frattini G
  let q := QuotientGroup.mk' (frattini G)
  have surj : Function.Surjective q := QuotientGroup.mk'_surjective _
  have commute : ∀ x y : Q, Commute x y := by
    intro x y
    obtain ⟨u, rfl⟩ := surj x
    obtain ⟨v, rfl⟩ := surj y
    apply commutatorElement_eq_one_iff_commute.mp
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff (N := frattini G) _).mpr
      (commutator_mem_frattini prime group u v)
  let H (i : Fin d) := Subgroup.zpowers (q (g i))
  have compatible : Pairwise (fun i j : Fin d =>
      ∀ x y : Q, x ∈ H i → y ∈ H j → Commute x y) := fun _ _ _ x y _ _ => commute x y
  let productMap := Subgroup.noncommPiCoprod compatible
  have generatedQ : Subgroup.closure (Set.range (q ∘ g)) = ⊤ := by
    rw [Set.range_comp, ← MonoidHom.map_closure, generates, Subgroup.map_top_of_surjective q surj]
  have surjProduct : Function.Surjective productMap := by
    apply MonoidHom.range_eq_top.mp
    change (Subgroup.noncommPiCoprod compatible).range = ⊤
    rw [Subgroup.noncommPiCoprod_range]
    apply top_unique
    rw [← generatedQ, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact Subgroup.mem_iSup_of_mem i (Subgroup.mem_zpowers (q (g i)))
  have hcard (i : Fin d) : Nat.card (H i) ≤ p := by
    have killed : (q (g i)) ^ p = 1 := by
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff (N := frattini G) _).mpr
        (pow_prime_mem_frattini prime group (g i))
    rw [Nat.card_zpowers]
    exact Nat.le_of_dvd prime.pos (orderOf_dvd_of_pow_eq_one killed)
  rw [Subgroup.index_eq_card]
  calc
    Nat.card Q ≤ Nat.card (∀ i : Fin d, H i) := Nat.card_le_card_of_surjective _ surjProduct
    _ = ∏ i : Fin d, Nat.card (H i) := Nat.card_pi
    _ ≤ ∏ _i : Fin d, p := Finset.prod_le_prod (fun i _ => hcard i)
    _ = p ^ d := by simp

theorem exists_characteristic_exponent_index_le_of_generators {G : Type*} [Group G] [Finite G]
    {p d : ℕ} (prime : p.Prime) (group : IsPGroup p G) (H : Subgroup G)
    (hExp : Monoid.exponent H = p) (hIndex : H.index = p)
    (g : Fin d → G) (generates : Subgroup.closure (Set.range g) = ⊤) :
    ∃ K : Subgroup G, K.Characteristic ∧ Monoid.exponent K = p ∧ K.index ≤ p ^ d := by
  obtain ⟨K, characteristic, exponent, index⟩ :=
    exists_characteristic_exponent_index_le_frattini prime group H hExp hIndex
  exact ⟨K, characteristic, exponent, index.trans (frattini_index_le_pow_of_generators prime group g generates)⟩

end CharacteristicPrimeExponent

#print axioms CharacteristicPrimeExponent.exists_characteristic_exponent_index_le_frattini
#print axioms CharacteristicPrimeExponent.exists_characteristic_exponent_index_le_of_generators
