import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Faces of finite convex hulls

A nonempty convex extreme subset of a finite convex hull is the hull of
the generators it contains, and it is exposed. The generators can repeat
and may be redundant. `ordinaryCount` counts these subsets. It includes
the whole polytope and excludes the empty face.
-/

noncomputable section
open scoped Classical Topology
open Set Module Filter
namespace Kalai.Hull

/-- Nonempty convex extreme subsets, with the whole polytope included. -/
def ordinaryCount {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Set E) :=
  Nat.card {S : Set E // S.Nonempty ∧ Convex ℝ S ∧ IsExtreme ℝ P S}

section
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ι → E)

theorem recover {S : Set E} (h : IsExtreme ℝ (convexHull ℝ (range p)) S)
    (hc : Convex ℝ S) : convexHull ℝ (p '' (p ⁻¹' S)) = S := by
  let P := convexHull ℝ (range p)
  let T := convexHull ℝ (p '' (p ⁻¹' S))
  have ht : T ⊆ S := convexHull_min (image_preimage_subset p S) hc
  have cv : Convex ℝ P := convex_convexHull _ _
  let U := {x ∈ P | x ∈ S → x ∈ T}
  have cu : Convex ℝ U := by
    refine convex_iff_openSegment_subset.mpr ?_
    intro x hx y hy z hz
    refine ⟨cv.openSegment_subset hx.1 hy.1 hz,fun hs => ?_⟩
    exact (convex_convexHull ℝ _).openSegment_subset
      (hx.2 (h.left_mem_of_mem_openSegment hx.1 hy.1 hs hz))
      (hy.2 (h.right_mem_of_mem_openSegment hx.1 hy.1 hs hz)) hz
  have sub : range p ⊆ U := by
    rintro _ ⟨i,rfl⟩
    exact ⟨subset_convexHull ℝ _ (mem_range_self _), fun hi =>
      subset_convexHull ℝ _ (mem_image_of_mem p (show i ∈ p ⁻¹' S from hi))⟩
  exact ht.antisymm (fun _ hx => (convexHull_min sub cu (h.subset hx)).2 hx)

end

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S P : Set E}

theorem extreme_affine (h : IsExtreme ℝ P S) (hc : Convex ℝ S)
    (hs : S.Nonempty) {x : E} (hp : x ∈ P) (ha : x ∈ affineSpan ℝ S) : x ∈ S := by
  obtain ⟨_,⟨y,hy,rfl⟩⟩ := (intrinsicInterior_nonempty hc).mpr hs
  let z : ℝ → affineSpan ℝ S := fun t =>
    ⟨t • (y.val - x) + y.val,(affineSpan ℝ S).smul_vsub_vadd_mem t y.property ha y.property⟩
  have hz : Continuous z := by
    exact Continuous.subtype_mk (by fun_prop : Continuous (fun t : ℝ => t • (y.val-x)+y.val)) _
  have ht : Tendsto z (𝓝[>] 0) (𝓝 y) := by
    have e : z 0 = y := Subtype.ext (by simp [z])
    exact e ▸ (hz.continuousAt (x := 0)).continuousWithinAt
  have hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), (z t).val ∈ S :=
    ht.eventually_mem (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨t,hts,ht⟩ := (hh.and self_mem_nhdsWithin).exists
  have pt : 0 < t := ht
  have hm : y.val ∈ openSegment ℝ x (z t).val := by
    refine ⟨t/(1+t),1/(1+t),by positivity,by positivity,?_,?_⟩
    · rw [← add_div,add_comm,div_self (by positivity)]
    change _ + _ • (t • (y.val-x) + y.val) = y.val
    rw [div_eq_inv_mul,div_eq_inv_mul, mul_smul,mul_smul,← smul_add,
      one_smul,show t • x + (t • (y.val-x) + y.val) = (1+t) • y.val by module,
      inv_smul_smul₀ (by positivity)]
  exact h.left_mem_of_mem_openSegment hp (h.subset hts) (show y ∈ (Subtype.val : affineSpan ℝ S → E) ⁻¹' S from interior_subset hy) hm

omit [FiniteDimensional ℝ E] in
private theorem bounded_constant (A : AffineSubspace ℝ E) {f : E →L[ℝ] ℝ} {u : ℝ}
    (h : ∀ a ∈ A, f a < u) {x y : E} (hx : x ∈ A) (hy : y ∈ A) :
    f x = f y := by
  by_contra ne
  let t := (u - f y) / (f x - f y)
  have g : f (t • (x-y) + y) < u := h _ (A.smul_vsub_vadd_mem t hx hy hy)
  rw [map_add,map_smul,map_sub,smul_eq_mul] at g
  unfold t at g
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ne),sub_add_cancel] at g
  exact (lt_irrefl _ g)


variable [Fintype ι] (p : ι → E)

/-- Every convex extreme subset of a finite hull is exposed. -/
theorem isExposed_of_extreme (h : IsExtreme ℝ (convexHull ℝ (range p)) S)
    (hc : Convex ℝ S) : IsExposed ℝ (convexHull ℝ (range p)) S := by
  rcases S.eq_empty_or_nonempty with e|hs
  · rw [e]; exact isExposed_empty
  let A := affineSpan ℝ S
  let B := range p \ S
  let T := convexHull ℝ B
  let Q := convexHull ℝ (range p)
  have outside : T ⊆ Q \ S := by
    apply convexHull_min _ (h.convex_sdiff (convex_convexHull _ _))
    exact fun _ hx => ⟨subset_convexHull ℝ _ hx.1,hx.2⟩
  have dj : Disjoint (A : Set E) T := by
    apply Set.disjoint_left.mpr
    intro x hx ht
    exact (outside ht).2 (extreme_affine h hc hs (outside ht).1 hx)
  have cb : IsCompact T :=
    Set.Finite.isCompact_convexHull ℝ ((Set.finite_range p).subset sdiff_subset)
  obtain ⟨f,u,v,ha,hu,hb⟩ := geometric_hahn_banach_closed_compact A.convex
    A.isClosed_of_finiteDimensional (convex_convexHull _ _) cb dj
  let F := {x ∈ Q | ∀ y ∈ Q, (-f) y ≤ (-f) x}
  obtain ⟨x,hx⟩ := hs
  have hx' : x ∈ A := subset_affineSpan _ _ hx
  have lt (z) (hz : z ∈ B) : f x < f z :=
    (ha x hx').trans (hu.trans (hb z (subset_convexHull ℝ _ hz)))
  have lower : Q ⊆ {z | f x ≤ f z} := by
    apply convexHull_min _ (convex_halfSpace_ge f.toLinearMap.isLinear _)
    intro z hz
    by_cases h : z ∈ S
    · exact (bounded_constant A ha hx' (subset_affineSpan _ _ h)).le
    exact (lt z ⟨hz,h⟩).le
  have e : S = F := by
    apply Set.Subset.antisymm
    · intro z hz
      refine ⟨h.subset hz, fun y hy => ?_⟩
      change -f y ≤ -f z
      apply neg_le_neg
      rw [bounded_constant A ha (subset_affineSpan _ _ hz) hx']
      exact lower hy
    · have face : IsExposed ℝ Q F := fun _ => ⟨-f,rfl⟩
      rw [← recover p face.isExtreme (face.convex (convex_convexHull _ _))]
      apply convexHull_min _ hc
      rintro _ ⟨i,hi,rfl⟩
      by_contra hn
      have le : -f x ≤ -f (p i) := hi.2 x (h.subset hx)
      exact (lt (p i) ⟨mem_range_self i,hn⟩).not_ge (neg_le_neg_iff.mp le)
  exact fun _ => ⟨-f,e⟩

end Kalai.Hull
