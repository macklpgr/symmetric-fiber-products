import Kalai.Hull

/-!
The least face through a point, with an explicit extension criterion.
All faces here are nonempty, convex and extreme in the sense of Mathlib.
-/

noncomputable section
open scoped Classical Topology
open Set Filter
namespace Kalai.Fiber
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {P : Set E} {S : Set E} {x y z : E}

abbrev Face (P : Set E) := {S : Set E // S.Nonempty ∧ Convex ℝ S ∧ IsExtreme ℝ P S}

def least (P : Set E) (x : E) : Set E :=
  {y ∈ P | ∃ t : ℝ, 0 < t ∧ t • (x-y) + x ∈ P}

theorem self_least (h : x ∈ P) : x ∈ least P x :=
  ⟨h,1,one_pos,by simpa using h⟩

theorem least_mono (h : P ⊆ S) : least P x ⊆ least S x := by
  rintro z ⟨hz,t,ht,k⟩
  exact ⟨h hz,t,ht,h k⟩

theorem least_sub (h : IsExtreme ℝ P S) (hx : x ∈ S) : least P x ⊆ S := by
  rintro y ⟨hy,t,ht,hm⟩
  apply h.left_mem_of_mem_openSegment hy hm hx
  refine ⟨t/(1+t),1/(1+t),by positivity,by positivity,?_,?_⟩
  · rw [← add_div,add_comm,div_self (by positivity)]
  rw [div_eq_inv_mul,div_eq_inv_mul,mul_smul,mul_smul,← smul_add,
    one_smul,show t • y + (t • (x-y) + x) = (1+t) • x by module,
    inv_smul_smul₀ (by positivity)]

theorem shrink (cv : Convex ℝ P) (hx : x ∈ P) {t s : ℝ}
    (hm : t • (x-y) + x ∈ P) (hs : 0 < s) (hle : s ≤ t) : s • (x-y) + x ∈ P := by
  have ht := hs.trans_le hle
  have m := cv.add_smul_mem hx (show x + t • (x-y) ∈ P by rwa [add_comm])
    (show s / t ∈ Icc (0:ℝ) 1 from ⟨by positivity, (div_le_one ht).mpr hle⟩)
  rw [smul_smul,div_mul_cancel₀ _ ht.ne', add_comm] at m
  exact m

theorem least_convex (cv : Convex ℝ P) (hx : x ∈ P) : Convex ℝ (least P x) := by
  rintro u ⟨hu,t,ht,hm⟩ v ⟨hv,s,hs,hn⟩ a b ha hb hab
  refine ⟨cv hu hv ha hb hab,min t s,lt_min ht hs,?_⟩
  have k := cv (shrink cv hx hm (lt_min ht hs) (min_le_left _ _))
    (shrink cv hx hn (lt_min ht hs) (min_le_right _ _)) ha hb hab
  rw [show b = 1-a by linarith] at k ⊢
  exact (show min t s • (x - (a • u + (1-a) • v)) + x =
      a • (min t s • (x-u) + x) + (1-a) • (min t s • (x-v) + x) by module) ▸ k


theorem least_extreme (cv : Convex ℝ P) (x : E) : IsExtreme ℝ P (least P x) := by
  refine ⟨fun _ h => h.1, ?_⟩
  rintro u hu v hv w ⟨_,t,ht,hm⟩ ⟨a,b,ha,hb,hab,rfl⟩
  have hd : 0 < 1+t*b := by positivity
  refine ⟨hu,t*a/(1+t*b),by positivity,?_⟩
  have g := cv hm hv (show 0 ≤ 1/(1+t*b) by positivity)
    (show 0 ≤ t*b/(1+t*b) by positivity) (by rw [← add_div,div_self hd.ne'])
  rw [div_eq_inv_mul,div_eq_inv_mul, mul_smul,mul_smul,← smul_add,one_smul] at g
  rw [div_eq_inv_mul,mul_smul]
  nth_rw 2 [← inv_smul_smul₀ hd.ne' x]
  rw [← smul_add,show (t*a) • (x-u) + (1+t*b) • x =
    (t • (x-(a • u+b • v)) + x) + (t*b) • v by
      rw [show a = 1-b by linarith]; module]
  exact g

def faceAt (cv : Convex ℝ P) (x : E) (hx : x ∈ P) : Face P :=
  ⟨least P x,⟨x,self_least hx⟩,least_convex cv hx,least_extreme cv _⟩

theorem least_trans (cv : Convex ℝ P) (h : y ∈ least P x) : least P y ⊆ least P x :=
  least_sub (least_extreme cv x) h

theorem least_segment (cv : Convex ℝ P) (h : y ∈ least P x) (hx : x ∈ P)
    (hz : z ∈ openSegment ℝ x y) : least P z = least P x := by
  have hm := (least_convex cv hx).openSegment_subset (self_least hx) h hz
  exact Set.Subset.antisymm (least_trans cv hm)
    (least_trans cv ((least_extreme cv z).left_mem_of_mem_openSegment hx h.1
      (self_least hm.1) hz))

variable [FiniteDimensional ℝ E]

theorem Face.witness (F : Face P) : ∃ x ∈ P, least P x = F.val := by
  obtain ⟨_,⟨y,hy,rfl⟩⟩ := (intrinsicInterior_nonempty F.property.2.1).mpr F.property.1
  have h : y.val ∈ F.val := show y ∈ (Subtype.val : affineSpan ℝ F.val → E) ⁻¹' F.val
    from interior_subset hy
  refine ⟨y.val,F.property.2.2.subset h,Set.Subset.antisymm
    (least_sub F.property.2.2 h) ?_⟩
  intro x hx
  have ha := subset_affineSpan ℝ F.val hx
  let z : ℝ → affineSpan ℝ F.val := fun t =>
    ⟨t • (y.val - x) + y.val,
      (affineSpan ℝ F.val).smul_vsub_vadd_mem t y.property ha y.property⟩
  have hz : Continuous z := by
    exact Continuous.subtype_mk (by fun_prop : Continuous (fun t : ℝ => t • (y.val-x)+y.val)) _
  have ht : Tendsto z (𝓝[>] 0) (𝓝 y) := by
    have e : z 0 = y := Subtype.ext (by simp [z])
    exact e ▸ (hz.continuousAt (x := 0)).continuousWithinAt
  have hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), (z t).val ∈ F.val :=
    ht.eventually_mem (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨t,hts,ht'⟩ := (hh.and self_mem_nhdsWithin).exists
  exact ⟨F.property.2.2.subset hx,t,ht',F.property.2.2.subset hts⟩


omit [FiniteDimensional ℝ E] in
/-- Two face labels agree if the two points extend past each other in the body. -/
theorem least_eq_iff (cv : Convex ℝ P) (h : x ∈ P) (k : y ∈ P) :
    least P x = least P y ↔ y ∈ least P x ∧ x ∈ least P y := by
  constructor
  · intro e
    exact ⟨e.symm ▸ self_least k,e ▸ self_least h⟩
  exact fun hg => (least_trans cv hg.2).antisymm (least_trans cv hg.1)

/-- Any complete system of labels for least faces counts ordinary faces. -/
theorem count_by_label {ι : Type*} (cv : Convex ℝ P) (label : P → ι)
    (h : ∀ x y : P, least P x.val = least P y.val ↔ label x = label y)
    (onto : Function.Surjective label) :
    Hull.ordinaryCount P = Nat.card ι := by
  choose pt mem eq using fun F : Face P => F.witness
  let f : Face P → ι := fun F => label ⟨pt F,mem F⟩
  have hi : Function.Injective f := by
    intro F G e
    have g := (h ⟨pt F,mem F⟩ ⟨pt G,mem G⟩).mpr e
    exact Subtype.ext ((eq F).symm.trans (g.trans (eq G)))
  have hs : Function.Surjective f := by
    intro i
    obtain ⟨x,rfl⟩ := onto i
    let F := faceAt cv x.val x.property
    exact ⟨F,(h ⟨pt F,mem F⟩ x).mp (eq F)⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)

def Poly (P : Set E) := ∃ V : Finset E, P = convexHull ℝ (V : Set E)

namespace Poly

omit [FiniteDimensional ℝ E] in
theorem convex (hp : Poly P) : Convex ℝ P := by
  obtain ⟨V,rfl⟩ := hp
  exact convex_convexHull _ _

omit [FiniteDimensional ℝ E] in
theorem data (hp : Poly P) : ∃ V : Finset E, P = convexHull ℝ (range (Subtype.val : V → E)) := by
  obtain ⟨V,h⟩ := hp
  have e : range (Subtype.val : V → E) = (V : Set E) := Subtype.range_coe_subtype
  exact ⟨V,by rw [e,h]⟩

omit [FiniteDimensional ℝ E] in
theorem finiteFaces (hp : Poly P) : Finite (Face P) := by
  obtain ⟨V,rfl⟩ := hp.data
  let p : V → E := Subtype.val
  apply Finite.of_injective (fun F : Face (convexHull ℝ (range p)) => p ⁻¹' F.val)
  intro F G h
  exact Subtype.ext (by rw [← Hull.recover p F.property.2.2 F.property.2.1,
    ← Hull.recover p G.property.2.2 G.property.2.1,show p ⁻¹' F.val = p ⁻¹' G.val from h])

theorem exposed (hp : Poly P) (F : Face P) : IsExposed ℝ P F.val := by
  obtain ⟨V,rfl⟩ := hp.data
  exact Hull.isExposed_of_extreme _ F.property.2.2 F.property.2.1

omit [FiniteDimensional ℝ E] in
theorem compact (hp : Poly P) (F : Face P) : IsCompact F.val := by
  obtain ⟨V,rfl⟩ := hp.data
  rw [← Hull.recover _ F.property.2.2 F.property.2.1]
  exact Set.Finite.isCompact_convexHull ℝ (Set.toFinite _ |>.image _)

end Poly
end Kalai.Fiber

