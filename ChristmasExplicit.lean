module

public import ChristmasAffineStatement
public import Mathlib.Tactic.FinCases

@[expose] public section


/-! Transfer to an explicit finite-colouring statement. -/
open Filter
namespace RefinedRamsey
open Page.Affine

theorem larger {k m n : ℕ} (hm : RamseyAt k m) (h : m ≤ n) : RamseyAt k n := by
  intro f hf
  let e : Fin m ↪ Fin n := ⟨Fin.castLE h, fun _ _ a => Fin.ext (congrArg (fun y : Fin n => y.val) a)⟩
  obtain ⟨c, S, hc, hs⟩ := hm (fun v w => f (e v) (e w)) (fun _ _ => hf _ _)
  refine ⟨c, S.map e, by rw [Finset.card_map, hc], ?_⟩
  intro v hv w hw hne
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hv
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hw
  exact hs x hx y hy (fun a => hne (congrArg e a))

theorem finite_of_claim (h : RamseyClaim) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, ⌊(18.73438331492 : ℝ)^k⌋₊ ≤ n →
      ∀ f : Fin n → Fin n → Fin 3, (∀ x y, f x y = f y x) →
        ∃ c : Fin 3, ∃ S : Finset (Fin n), S.card = k ∧
          ∀ v ∈ S, ∀ w ∈ S, v ≠ w → f v w = c := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 h.2
  exact ⟨K,fun k hk n hn => larger (h.1 k) ((Nat.le_floor (hK k hk).1.le).trans hn)⟩

theorem least_of_claim (h : RamseyClaim) :
    ∀ k : ℕ, IsLeast {n : ℕ | RamseyAt k n} (R₃ k) :=
  fun k => ⟨h.1 k, fun _ hn => Nat.sInf_le hn⟩


/-- Relabel the three colours without changing the order of the graph. -/
theorem relabel {a b c n : ℕ} (h : TripleAt a b c n) (σ : Equiv.Perm (Fin 3)) :
    TripleAt (![a,b,c] (σ 0)) (![a,b,c] (σ 1)) (![a,b,c] (σ 2)) n := by
  intro f hf
  obtain ⟨i,S,hi,hS⟩ := h (fun x y => σ (f x y))
    (fun x y => congrArg σ (hf x y))
  refine ⟨σ.symm i,S,?_,?_⟩
  · have hvec : ![![a,b,c] (σ 0), ![a,b,c] (σ 1), ![a,b,c] (σ 2)] =
        fun j : Fin 3 => ![a,b,c] (σ j) := by
      funext j
      fin_cases j <;> rfl
    rw [hvec]
    simpa using hi
  · intro x hx y hy hne
    exact σ.eq_symm_apply.mpr (hS x hx y hy hne)

end RefinedRamsey
