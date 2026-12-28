import Kalai.FiberSlab

/-!
# One-dimensional fiber products of centrally symmetric polytopes

All face counts below are numbers of nonempty convex extreme subsets.
The result requires no flag, volume or dimension inequalities. The two
functionals need only be nonconstant on the factors.
-/

noncomputable section
open scoped Classical
open Set
namespace Kalai.Fiber

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {P : Set E} {Q : Set G}

def SlabBound (P : Set E) (a : E →L[ℝ] ℝ) (u : ℝ) : Prop :=
  0 ≤ u ∧ u ≤ 3 * Hull.ordinaryCount (slab P a 0) ∧
    ∀ t : ℝ, 0 < t → u ≤ Hull.ordinaryCount (slab P a t)

/-- The best lower bound valid for all slabs, weighting the central
section by a factor of three. -/
def rate (P : Set E) (a : E →L[ℝ] ℝ) : ℝ :=
  min (3 * Hull.ordinaryCount (slab P a 0))
    (⨅ t : {t : ℝ // 0 < t}, (Hull.ordinaryCount (slab P a t) : ℝ))

theorem rate_bound (P : Set E) (a : E →L[ℝ] ℝ) : SlabBound P a (rate P a) := by
  let : Nonempty {t : ℝ // 0 < t} := ⟨⟨1,one_pos⟩⟩
  let f (t : {t : ℝ // 0 < t}) : ℝ := Hull.ordinaryCount (slab P a t)
  have h : ∀ t, 0 ≤ f t := fun t => Nat.cast_nonneg _
  have l : BddBelow (range f) := ⟨0,by rintro _ ⟨i,rfl⟩; exact h i⟩
  unfold rate
  exact ⟨le_min (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (le_ciInf h),
    min_le_left _ _,fun t ht => (min_le_right _ _).trans (ciInf_le l ⟨t,ht⟩)⟩

variable (hp : Poly P) (a : E →L[ℝ] ℝ) (sp : ∀ x ∈ P, -x ∈ P) (ha : ∃ x ∈ P, 0 < a x)

include hp ha in
theorem slab_top : ∃ t : ℝ, 0 < t ∧ slab P a t = P := by
  have cp : IsCompact P := by
    obtain ⟨V,rfl⟩ := hp
    exact Set.Finite.isCompact_convexHull ℝ V.finite_toSet
  obtain ⟨x,hx,_⟩ := ha
  obtain ⟨y,_,h⟩ := cp.exists_isMaxOn ⟨x,hx⟩ a.continuous.abs.continuousOn
  refine ⟨|a y|+1,by positivity,Set.Subset.antisymm (fun _ h => h.1) ?_⟩
  intro z hz
  exact ⟨hz,abs_le.mp ((show |a z| ≤ |a y| from h hz).trans (by linarith))⟩


variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]

theorem family_bound [Fintype (Face P)] {u : ℝ} (hu : SlabBound P a u) :
    (family hp a sp ha).Bound u := by
  refine ⟨hu.1,?_,?_,?_⟩
  · simpa only [Family.C,family,zero_count hp a] using hu.2.1
  · intro t ht
    simpa only [Family.slab,family,pos_count hp a sp ht] using hu.2.2 t ht
  · obtain ⟨t,ht,e⟩ := slab_top hp a ha
    have h := hu.2.2 t ht
    rw [e,Hull.ordinaryCount,Nat.card_eq_fintype_card] at h
    exact h

variable (hq : Poly Q) (b : G →L[ℝ] ℝ) (sq : ∀ y ∈ Q, -y ∈ Q) (hb : ∃ y ∈ Q, 0 < b y)

include hp sp ha hq sq hb

/-- The stronger estimate with the exact central contribution. -/
theorem product_strong {u v : ℝ} (hu : SlabBound P a u) (hv : SlabBound Q b v) :
    (Hull.ordinaryCount (slab P a 0) : ℝ) * Hull.ordinaryCount (slab Q b 0) +
      2 * cost u (Hull.ordinaryCount (slab P a 0)) * cost v (Hull.ordinaryCount (slab Q b 0))
    ≤ Hull.ordinaryCount (product P Q a b) := by
  let := hp.finiteFaces
  let := hq.finiteFaces
  let : Fintype (Face P) := Fintype.ofFinite _
  let : Fintype (Face Q) := Fintype.ofFinite _
  rw [zero_count hp,zero_count hq,product_count hp hq]
  have g := Family.count_strong (family hp a sp ha) (family hq b sq hb)
    (family_bound hp a sp ha hu) (family_bound hq b sq hb hv)
  simpa only [Family.C,Family.count,family] using g


/-- Multiplicative estimate from lower bounds for the slabs of each factor. -/
theorem product_mul {u v : ℝ} (hu : SlabBound P a u) (hv : SlabBound Q b v) :
    u * v ≤ 3 * Hull.ordinaryCount (product P Q a b) := by
  have h := product_strong hp a sp ha hq b sq hb hu hv
  exact (finish hu.1 hv.1 hu.2.1 hv.2.1).trans (mul_le_mul_of_nonneg_left h (by norm_num))

/-- Unconditional estimate for the one-dimensional fiber product. -/
theorem product_rate :
    rate P a * rate Q b ≤ 3 * Hull.ordinaryCount (product P Q a b) :=
  product_mul hp a sp ha hq b sq hb (rate_bound P a) (rate_bound Q b)

/-- For factors of dimensions k+1 and l+1 the hypotheses below are just
the conjectured numbers for the two central sections and the positive-width
slabs. All hypotheses involve counts on the factors only. -/
theorem product_three (k l : ℕ)
    (zp : 3^k ≤ Hull.ordinaryCount (slab P a 0))
    (zq : 3^l ≤ Hull.ordinaryCount (slab Q b 0))
    (pp : ∀ t : ℝ, 0 < t → 3^(k+1) ≤ Hull.ordinaryCount (slab P a t))
    (pq : ∀ t : ℝ, 0 < t → 3^(l+1) ≤ Hull.ordinaryCount (slab Q b t)) :
    3^(k+l+1) ≤ Hull.ordinaryCount (product P Q a b) := by
  have mk {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {K : Set D}
      (f : D →L[ℝ] ℝ) {n : ℕ}
      (z : 3^n ≤ Hull.ordinaryCount (slab K f 0))
      (p : ∀ t : ℝ, 0 < t → 3^(n+1) ≤ Hull.ordinaryCount (slab K f t)) :
      SlabBound K f ((3:ℝ)^(n+1)) := by
    refine ⟨by positivity,?_,fun t ht => by exact_mod_cast p t ht⟩
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast z) (by norm_num)
  have h := product_mul hp a sp ha hq b sq hb (mk a zp pp) (mk b zq pq)
  have he : (3:ℝ)^(k+1) * 3^(l+1) = 3 * 3^(k+l+1) := by
    rw [pow_succ,pow_succ,pow_succ,pow_add]
    ring
  rw [he] at h
  exact_mod_cast le_of_mul_le_mul_left h (by norm_num : (0:ℝ) < 3)

end Kalai.Fiber

