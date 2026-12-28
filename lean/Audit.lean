import Kalai

/-!
The statements below use only Mathlib's definitions. A polytope is the convex
hull of a finite set, and a face is a nonempty convex extreme subset, so the
whole polytope is counted and the empty face is not.
-/

open Set

noncomputable section
namespace Audit

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- The number of nonempty faces. -/
def N {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Set E) : ℕ :=
  Nat.card {S : Set E // S.Nonempty ∧ Convex ℝ S ∧ IsExtreme ℝ P S}

/-- If `u` and `v` are at most three times the central count and at most every
slab count, then `C C' + (u - C)₊ (v - C')₊ / 2` is a lower bound for the number
of faces of the fiber product, and so is `u v / 3`. -/
theorem interval (U : Finset E) (W : Finset G) (a : E →L[ℝ] ℝ) (b : G →L[ℝ] ℝ)
    (sU : ∀ x ∈ convexHull ℝ (U : Set E), -x ∈ convexHull ℝ (U : Set E))
    (sW : ∀ y ∈ convexHull ℝ (W : Set G), -y ∈ convexHull ℝ (W : Set G))
    (hU : ∃ x ∈ convexHull ℝ (U : Set E), 0 < a x)
    (hW : ∃ y ∈ convexHull ℝ (W : Set G), 0 < b y)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (u0 : u ≤ 3 * N {x ∈ convexHull ℝ (U : Set E) | a x = 0})
    (v0 : v ≤ 3 * N {y ∈ convexHull ℝ (W : Set G) | b y = 0})
    (us : ∀ s : ℝ, 0 < s → u ≤ N {x ∈ convexHull ℝ (U : Set E) | |a x| ≤ s})
    (vs : ∀ s : ℝ, 0 < s → v ≤ N {y ∈ convexHull ℝ (W : Set G) | |b y| ≤ s}) :
    let C : ℝ := N {x ∈ convexHull ℝ (U : Set E) | a x = 0}
    let C' : ℝ := N {y ∈ convexHull ℝ (W : Set G) | b y = 0}
    let T : ℝ := N {z : E × G | z.1 ∈ convexHull ℝ (U : Set E) ∧
      z.2 ∈ convexHull ℝ (W : Set G) ∧ a z.1 = b z.2}
    C * C' + max (u - C) 0 * max (v - C') 0 / 2 ≤ T ∧ u * v / 3 ≤ T := by
  have zero {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] (P : Set D) (f : D →L[ℝ] ℝ) :
      Kalai.Fiber.slab P f 0 = {x ∈ P | f x = 0} := by
    ext x
    simp only [Kalai.Fiber.slab, mem_ofPred_eq, neg_zero]
    exact and_congr_right fun _ => ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  have pos {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] (P : Set D) (f : D →L[ℝ] ℝ)
      (s : ℝ) : Kalai.Fiber.slab P f s = {x ∈ P | |f x| ≤ s} := by
    ext x
    simp only [Kalai.Fiber.slab, mem_ofPred_eq, abs_le]
  have bu : Kalai.Fiber.SlabBound (convexHull ℝ (U : Set E)) a u :=
    ⟨hu, by rw [zero]; exact u0, fun s hs => by rw [pos]; exact us s hs⟩
  have bv : Kalai.Fiber.SlabBound (convexHull ℝ (W : Set G)) b v :=
    ⟨hv, by rw [zero]; exact v0, fun s hs => by rw [pos]; exact vs s hs⟩
  intro C C' T
  constructor
  · have h := Kalai.Fiber.product_strong ⟨U, rfl⟩ a sU hU ⟨W, rfl⟩ b sW hW bu bv
    rw [zero, zero] at h
    change C * C' + 2 * Kalai.Fiber.cost u C * Kalai.Fiber.cost v C' ≤ T at h
    have half (x : ℝ) : max (x / 2) 0 = max x 0 / 2 := by
      rcases le_total x 0 with k | k
      · rw [max_eq_right k, max_eq_right (by linarith)]; norm_num
      · rw [max_eq_left k, max_eq_left (by linarith)]
    unfold Kalai.Fiber.cost at h
    rw [half, half] at h
    linarith
  · have h := Kalai.Fiber.product_mul ⟨U, rfl⟩ a sU hU ⟨W, rfl⟩ b sW hW bu bv
    change u * v ≤ 3 * T at h
    linarith

end Audit

#print axioms Kalai.Fiber.product_strong
#print axioms Kalai.Fiber.product_rate
#print axioms Kalai.Fiber.product_three
#print axioms Audit.interval
