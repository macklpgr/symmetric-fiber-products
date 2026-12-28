import Kalai.FiberProfile

/-! Tilt a support functional until a face at level zero acquires a
point of positive height. Its old face is recovered by intersecting
the new one with the level hyperplane. -/

noncomputable section
open scoped Classical
open Set
namespace Kalai.Fiber

theorem card_ind {ι : Type*} [Fintype ι] (p : ι → Prop) :
    (Nat.card {i // p i} : ℝ) = ∑ i, ind (p i) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [ind]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
  (hp : Poly P) (a : E →L[ℝ] ℝ) (ha : ∃ x ∈ P, 0 < a x)

include hp ha in
theorem tilt (f : E →L[ℝ] ℝ) (c : ℝ) (hf : ∀ x ∈ P, f x ≤ c)
    (hz : ∀ x ∈ P, f x = c → a x = 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ x ∈ P, f x + t * a x ≤ c) ∧
      ∃ y ∈ P, 0 < a y ∧ f y + t * a y = c := by
  obtain ⟨V,rfl⟩ := hp
  let U := V.filter fun v => 0 < a v
  have hu : U.Nonempty := by
    by_contra hn
    have sub : convexHull ℝ (V : Set E) ⊆ {x | a x ≤ 0} := by
      apply convexHull_min _ (convex_halfSpace_le a.toLinearMap.isLinear _)
      intro x hx
      exact le_of_not_gt fun h => hn ⟨x,Finset.mem_filter.mpr ⟨hx,h⟩⟩
    obtain ⟨x,hx,h⟩ := ha
    exact h.not_ge (sub hx)
  obtain ⟨y,hy,hm⟩ := U.exists_min_image (fun v => (c - f v)/a v) hu
  obtain ⟨uy,py⟩ := Finset.mem_filter.mp hy
  have ky := subset_convexHull ℝ (V : Set E) uy
  let t := (c - f y) / a y
  have ly : f y < c := (hf y ky).lt_of_ne fun h => py.ne' (hz y ky h)
  have ht : 0 < t := div_pos (sub_pos.mpr ly) py
  refine ⟨t,ht,?_,y,ky,py,by dsimp [t]; rw [div_mul_cancel₀ _ py.ne']; ring⟩
  change convexHull ℝ (V : Set E) ⊆ {x | (f+t • a) x ≤ c}
  apply convexHull_min _ (convex_halfSpace_le (f+t • a).toLinearMap.isLinear _)
  intro x hx
  change f x + t*a x ≤ c
  by_cases h : 0 < a x
  · have m : t ≤ (c - f x)/a x := hm x (Finset.mem_filter.mpr ⟨hx,h⟩)
    linarith [(le_div_iff₀ h).mp m]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le
    (not_lt.mp h))).trans (hf x (subset_convexHull ℝ _ hx))


variable [FiniteDimensional ℝ E]

include ha in
theorem upper_face (F : Face P) (h : (profile hp a F).point 0) :
    ∃ G : Face P, (profile hp a G).start 0 ∧ G.val ∩ {x | a x = 0} = F.val := by
  have z (x) (hx : x ∈ F.val) : a x = 0 := by
    have m := (profile_spec hp a F).mem x hx
    linarith [h.1,h.2]
  obtain ⟨u,hu⟩ := F.property.1
  have pu := F.property.2.2.subset hu
  obtain ⟨f,hf⟩ := hp.exposed F F.property.1
  have le (x) (hx : x ∈ P) : f x ≤ f u := by
    rw [hf] at hu
    exact hu.2 _ hx
  have eq (x) : x ∈ F.val ↔ x ∈ P ∧ f x = f u := by
    rw [hf]
    exact ⟨fun hh => ⟨hh.1,(le x hh.1).antisymm (hh.2 u pu)⟩,
      fun hh => ⟨hh.1,fun y hy => (le y hy).trans_eq hh.2.symm⟩⟩
  obtain ⟨t,ht,ub,y,py,ay,gy⟩ := tilt hp a ha f (f u) le
    (fun x hx e => z _ ((eq x).mpr ⟨hx,e⟩))
  let g : E →L[ℝ] ℝ := f + t • a
  let S := {x ∈ P | ∀ v ∈ P, g v ≤ g x}
  have ex : IsExposed ℝ P S := fun _ => ⟨g,rfl⟩
  have sy : y ∈ S := ⟨py,fun v hv => (ub v hv).trans_eq gy.symm⟩
  let G : Face P := ⟨S,⟨y,sy⟩,ex.convex hp.convex,ex.isExtreme⟩
  have top (x) (hx : x ∈ G.val) : f x + t*a x = f u :=
    (ub x hx.1).antisymm (gy.symm.trans_le (hx.2 y py))
  have recov : G.val ∩ {x | a x = 0} = F.val := by
    ext x
    constructor
    · rintro ⟨hx,ax⟩
      have e := top x hx
      exact (eq x).mpr ⟨hx.1,by simpa [show a x = 0 from ax] using e⟩
    intro hx
    obtain ⟨px,fx⟩ := (eq x).mp hx
    have e : g x = f u := by change f x + t*a x = f u; simp [z x hx,fx]
    exact ⟨⟨px,fun v hv => (ub v hv).trans_eq e.symm⟩,z x hx⟩
  have w := profile_spec hp a G
  obtain ⟨x,hx,ex'⟩ := w.low
  have lo : 0 ≤ a x := nonneg_of_mul_nonneg_right
    (by linarith [le x hx.1, top x hx] : 0 ≤ t * a x) ht
  have gu : u ∈ G.val := (show u ∈ G.val ∩ {v | a v = 0} from recov.symm ▸ hu).1
  exact ⟨G,⟨((w.mem u gu).1.trans_eq (z u hu)).antisymm (lo.trans_eq ex'),
    ay.trans_le (w.mem y sy).2⟩,recov⟩


include ha in
theorem tangent [Fintype (Face P)] :
    ∑ i : Face P, ind ((profile hp a i).point 0) ≤ ∑ i : Face P, (profile hp a i).S 0 := by
  let p (F : Face P) := (profile hp a F).point 0
  let q (F : Face P) := (profile hp a F).start 0
  choose g hg eg using fun F : {i // p i} => upper_face hp a ha F.val F.property
  let f : {i // p i} → {i // q i} := fun F => ⟨g F,hg F⟩
  have hi : Function.Injective f := by
    intro F G e
    have he : g F = g G := congrArg Subtype.val e
    exact Subtype.ext (Subtype.ext (by rw [← eg F,← eg G,he]))
  have h := Nat.cast_le (α := ℝ) |>.mpr (Nat.card_le_card_of_injective f hi)
  rw [card_ind p, card_ind q] at h
  simpa [p,q,Window.S] using h

def family [Fintype (Face P)] (hp : Poly P) (a : E →L[ℝ] ℝ)
    (sym : ∀ x ∈ P, -x ∈ P) (ha : ∃ x ∈ P, 0 < a x) : Family (Face P) where
  w := profile hp a
  opp := oppEquiv sym
  rev := profile_flip sym hp a
  tangent := tangent hp a ha

end Kalai.Fiber

