import Mathlib

/-!
# The product step in rank two

For a product ring `A₁ × A₂`, primitive vectors and bases split into pairs.  These lemmas
are the two algebraic steps of the product theorem, stated for abstract edge relations:
a function additive on pairs of edges has mixed second differences that are constant along
common neighbours, and a function with vanishing mixed differences splits as a sum.
-/

namespace GrothendieckRank

variable {X₁ X₂ H : Type*} [AddCommGroup X₁] [AddCommGroup X₂] [AddCommGroup H]

/-- Additivity on pairs of edges in the two factors. -/
def PairAdd (E₁ : X₁ → X₁ → Prop) (E₂ : X₂ → X₂ → Prop) (h : X₁ × X₂ → H) : Prop :=
  ∀ x y u v, E₁ x y → E₂ u v → h (x + y, u + v) = h (x, u) + h (y, v)

/-- Two vectors with a common neighbour `z` give the same difference in the second factor. -/
theorem diff_common_neighbour {E₁ : X₁ → X₁ → Prop} {E₂ : X₂ → X₂ → Prop}
    (hE : ∀ z y, E₁ z y → E₁ (z - y) y) {h : X₁ × X₂ → H} (hh : PairAdd E₁ E₂ h)
    {z y y' : X₁} (hy : E₁ z y) (hy' : E₁ z y') {x u u' : X₂} (hu : E₂ x u) (hu' : E₂ x u') :
    h (y, u) - h (y, u') = h (y', u) - h (y', u') := by
  have a1 := hh (z - y) y x u (hE z y hy) hu
  have a2 := hh (z - y) y x u' (hE z y hy) hu'
  have b1 := hh (z - y') y' x u (hE z y' hy') hu
  have b2 := hh (z - y') y' x u' (hE z y' hy') hu'
  simp only [sub_add_cancel] at a1 a2 b1 b2
  have e1 : h (y, u) - h (y, u') = h (z, x + u) - h (z, x + u') := by rw [a1, a2]; abel
  have e2 : h (y', u) - h (y', u') = h (z, x + u) - h (z, x + u') := by rw [b1, b2]; abel
  rw [e1, e2]

omit [AddCommGroup X₁] [AddCommGroup X₂] in
/-- Vanishing mixed differences give a splitting into two functions of one variable. -/
theorem split_of_mixed {h : X₁ × X₂ → H} (p₁ : X₁) (p₂ : X₂)
    (hm : ∀ x x' u u', h (x, u) - h (x, u') - h (x', u) + h (x', u') = 0) :
    ∀ x u, h (x, u) = h (x, p₂) + (h (p₁, u) - h (p₁, p₂)) := by
  intro x u
  have := hm x p₁ u p₂
  rw [← sub_eq_zero]
  rw [← this]; abel

/-- If `g₁ + g₂` is additive on pairs of edges, then `g₁ + C` and `g₂ - C` are additive on
edges for one constant `C`, provided each factor has at least one edge. -/
theorem split_constant {E₁ : X₁ → X₁ → Prop} {E₂ : X₂ → X₂ → Prop} (g₁ : X₁ → H) (g₂ : X₂ → H)
    (hh : ∀ x y u v, E₁ x y → E₂ u v → g₁ (x + y) + g₂ (u + v) = g₁ x + g₂ u + (g₁ y + g₂ v))
    {u₀ v₀ : X₂} (h₀ : E₂ u₀ v₀) {x₀ y₀ : X₁} (h₁ : E₁ x₀ y₀) :
    ∃ C : H, (∀ x y, E₁ x y → g₁ (x + y) + C = (g₁ x + C) + (g₁ y + C)) ∧
      (∀ u v, E₂ u v → g₂ (u + v) - C = (g₂ u - C) + (g₂ v - C)) := by
  refine ⟨g₂ u₀ + g₂ v₀ - g₂ (u₀ + v₀), fun x y hxy => ?_, fun u v huv => ?_⟩
  · have e := hh x y u₀ v₀ hxy h₀
    rw [← sub_eq_zero] at e ⊢
    rw [← e]; abel
  · have e := hh x₀ y₀ u v h₁ huv
    have e2 := hh x₀ y₀ u₀ v₀ h₁ h₀
    rw [← sub_eq_zero] at e e2 ⊢
    have : g₂ (u + v) - (g₂ u₀ + g₂ v₀ - g₂ (u₀ + v₀)) -
        ((g₂ u - (g₂ u₀ + g₂ v₀ - g₂ (u₀ + v₀))) + (g₂ v - (g₂ u₀ + g₂ v₀ - g₂ (u₀ + v₀))))
        = (g₁ (x₀ + y₀) + g₂ (u + v) - (g₁ x₀ + g₂ u + (g₁ y₀ + g₂ v))) -
          (g₁ (x₀ + y₀) + g₂ (u₀ + v₀) - (g₁ x₀ + g₂ u₀ + (g₁ y₀ + g₂ v₀))) := by abel
    rw [this, e, e2, sub_zero]

end GrothendieckRank
