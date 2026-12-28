module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.VecNotation

public import ChristmasFaster

public section
open Filter

/-- Theorem 1. For each positive target triple one winning order has the
stated log bound, with a single constant for all triples. Only off-diagonal
pairs matter. The least winning order therefore satisfies the same bound. -/
theorem ChristmasRamsey.uniform :
    ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ∃ n : ℕ, 0 < n ∧ Real.log n ≤ 0.9767868385 * ((a:ℝ)+b+c) + C ∧
        ∀ f : Fin n → Fin n → Fin 3, (∀ v w, f v w = f w v) →
          ∃ (i : Fin 3) (S : Finset (Fin n)), S.card = ![a,b,c] i ∧
            ∀ v ∈ S, ∀ w ∈ S, v ≠ w → f v w = i := by
  obtain ⟨C,h⟩ := RefinedRamsey.all_orders
  refine ⟨C, ?_⟩
  intro a b c ha hb hc
  obtain ⟨hn,hr⟩ := h a b c ha hb hc
  exact ⟨Page.Affine.Rabc a b c, hn, hr, Page.Affine.three_orders.1 a b c⟩

/-- The diagonal growth rate and strict rounding. The winning orders in
the infimum are nonempty by the uniform statement for positive targets. -/
theorem ChristmasRamsey.growth :
    limsup (fun k : ℕ => ((sInf {n : ℕ |
      ∀ f : Fin n → Fin n → Fin 3, (∀ v w, f v w = f w v) →
        ∃ (i : Fin 3) (S : Finset (Fin n)), S.card = k ∧
          ∀ v ∈ S, ∀ w ∈ S, v ≠ w → f v w = i} : ℕ) : ℝ)^((k:ℝ)⁻¹))
      atTop ≤ Real.exp 2.9303605155 ∧ Real.exp 2.9303605155 < 18.73438331492 := by
  exact RefinedRamsey.limiting

/-- Every symmetric three-colouring at or above the floored threshold
has a monochromatic clique of exactly k vertices, for all sufficiently large k. -/
theorem ChristmasRamsey.diagonal :
    ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, ⌊(18.73438331492 : ℝ)^k⌋₊ ≤ n →
      ∀ f : Fin n → Fin n → Fin 3, (∀ x y, f x y = f y x) →
        ∃ c : Fin 3, ∃ S : Finset (Fin n), S.card = k ∧
          ∀ v ∈ S, ∀ w ∈ S, v ≠ w → f v w = c := by
  exact RefinedRamsey.finite_colouring
