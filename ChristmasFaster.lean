module

public import ChristmasAffineMain
public import ChristmasExplicit

@[expose] public section


/-! Bounds proved directly from the finite certificates in this project. -/
open Page.Affine Filter Real
namespace RefinedRamsey

theorem diagonal :
    ∃ K : ℕ, ∀ k ≥ K, (R₃ k : ℝ) < (18.73438331492 : ℝ)^k := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 ramsey.2
  exact ⟨K, fun k hk => (hK k hk).1⟩

theorem finite_colouring :
    ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, ⌊(18.73438331492 : ℝ)^k⌋₊ ≤ n →
      ∀ f : Fin n → Fin n → Fin 3, (∀ x y, f x y = f y x) →
        ∃ c : Fin 3, ∃ S : Finset (Fin n), S.card = k ∧
          ∀ v ∈ S, ∀ w ∈ S, v ≠ w → f v w = c :=
  finite_of_claim ramsey

theorem least_order : ∀ k : ℕ, IsLeast {n : ℕ | RamseyAt k n} (R₃ k) :=
  least_of_claim ramsey

theorem limiting :
    limsup (fun k : ℕ => (R₃ k:ℝ)^((k:ℝ)⁻¹)) atTop ≤ exp (2.9303605155) ∧
    exp (2.9303605155) < 18.73438331492 :=
  ⟨Page.Affine.root.1, Page.Affine.root.2.1⟩

theorem all_orders :
    ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      0 < Rabc a b c ∧ log (Rabc a b c) ≤ 0.9767868385 * ((a:ℝ)+b+c) + C :=
  three_orders.2
end RefinedRamsey
