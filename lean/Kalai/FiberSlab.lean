import Kalai.FiberProduct

/-! Counts for a slab, including a zero-width slab. The labels are the
least original face and the active boundary of the slab. -/

noncomputable section
open scoped Classical Topology
open Set Filter
namespace Kalai.Fiber
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
  (hp : Poly P) (a : E →L[ℝ] ℝ)

/-- The central section is the special case `t = 0`. -/
def slab (P : Set E) (a : E →L[ℝ] ℝ) (t : ℝ) := {x ∈ P | -t ≤ a x ∧ a x ≤ t}

include hp in
theorem slab_convex (t : ℝ) : Convex ℝ (slab P a t) :=
  hp.convex.inter ((convex_halfSpace_ge a.toLinearMap.isLinear _).inter
    (convex_halfSpace_le a.toLinearMap.isLinear _))

def tag (t x : ℝ) : Fin 3 := if x = t then 1 else if x = -t then 2 else 0

theorem tag_eq {t s y : ℝ} (hs : -t ≤ s ∧ s ≤ t) (hy : -t ≤ y ∧ y ≤ t) :
    tag t s = tag t y ↔ s = y ∨ (-t < s ∧ s < t ∧ -t < y ∧ y < t) := by
  unfold tag
  split_ifs <;> norm_num <;> grind

theorem touch {x y : E} {t : ℝ} (hx : x ∈ slab P a t) (hy : y ∈ least (slab P a t) x) :
    a x = a y ∨ -t < a x ∧ a x < t := by
  obtain ⟨⟨_,l,u⟩,s,hs,_,L,U⟩ := hy
  have h := hx.2
  simp only [map_add,map_smul,map_sub,smul_eq_mul] at L U
  rcases lt_trichotomy (a x) (a y) with p|p|p
  · exact Or.inr ⟨by linarith [mul_neg_of_pos_of_neg hs (sub_neg.mpr p)],p.trans_le u⟩
  · exact Or.inl p
  exact Or.inr ⟨l.trans_lt p, by linarith [mul_pos hs (sub_pos.mpr p)]⟩


include hp in
theorem lift_touch {x y : E} {t : ℝ} (hx : x ∈ slab P a t) (hy : y ∈ slab P a t)
    (h : y ∈ least P x) (g : a x = a y ∨ -t < a x ∧ a x < t) :
    y ∈ least (slab P a t) x := by
  obtain ⟨_,s,hs,k⟩ := h
  rcases g with e|e
  · exact ⟨hy,s,hs,k,by simpa [← e] using hx.2⟩
  let f (r : ℝ) := a (r • (x-y) + x)
  have hc : Continuous f := by unfold f; fun_prop
  have h0 : f 0 ∈ Ioo (-t) t := by simpa [f] using e
  have w : ∀ᶠ r in 𝓝[>] (0:ℝ), f r ∈ Ioo (-t) t :=
    (hc.continuousAt (x := 0)).continuousWithinAt.eventually
      (isOpen_Ioo.eventually_mem h0)
  have l : ∀ᶠ r in 𝓝[>] (0:ℝ), r < s :=
    (eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hl,hp'⟩ := (w.and (l.and self_mem_nhdsWithin)).exists
  exact ⟨hy,r,hp',shrink hp.convex hx.1 k hp' hl.le,hr.1.le,hr.2.le⟩

include hp in
theorem slab_equal {x y : E} {t : ℝ} (hx : x ∈ slab P a t) (hy : y ∈ slab P a t) :
    least (slab P a t) x = least (slab P a t) y ↔
      least P x = least P y ∧ tag t (a x) = tag t (a y) := by
  rw [least_eq_iff (slab_convex hp a t) hx hy,least_eq_iff hp.convex hx.1 hy.1,
    tag_eq hx.2 hy.2]
  constructor
  · rintro ⟨xy,yx⟩
    have h : slab P a t ⊆ P := fun _ j => j.1
    refine ⟨⟨least_mono h xy,least_mono h yx⟩,?_⟩
    rcases touch a hx xy with e|m
    · exact Or.inl e
    rcases touch a hy yx with e|n
    · exact Or.inl e.symm
    exact Or.inr ⟨m.1,m.2,n⟩
  rintro ⟨⟨xy,yx⟩,e|m⟩
  · exact ⟨lift_touch hp a hx hy xy (Or.inl e),lift_touch hp a hy hx yx (Or.inl e.symm)⟩
  exact ⟨lift_touch hp a hx hy xy (Or.inr ⟨m.1,m.2.1⟩),
    lift_touch hp a hy hx yx (Or.inr m.2.2)⟩


def located (t : ℝ) (w : Window) (i : Fin 3) : Prop :=
  ∃ y, w.has y ∧ -t ≤ y ∧ y ≤ t ∧ tag t y = i

theorem located_top (w : Window) {t : ℝ} (ht : 0 ≤ t) : located t w 1 ↔ w.has t := by
  constructor
  · rintro ⟨y,hy,_,_,g⟩
    unfold tag at g
    split_ifs at g <;> first | subst y; exact hy | contradiction
  exact fun h => ⟨t,h,by linarith,le_rfl,by simp [tag]⟩

theorem located_interior (w : Window) (t : ℝ) : located t w 0 ↔ w.hits t := by
  constructor
  · rintro ⟨y,hy,l,u,g⟩
    unfold tag at g
    split_ifs at g with e f
    · contradiction
    · contradiction
    exact ⟨y,l.lt_of_ne (Ne.symm f),u.lt_of_ne e,hy⟩
  rintro ⟨y,l,u,h⟩
  exact ⟨y,h,l.le,u.le,by simp [tag,u.ne,l.ne']⟩

theorem located_bottom (w : Window) {t : ℝ} : located t w 2 ↔ 0 < t ∧ w.has (-t) := by
  constructor
  · rintro ⟨y,hy,_,u,g⟩
    unfold tag at g
    split_ifs at g with e f
    · contradiction
    · subst y
      exact ⟨by linarith [u.lt_of_ne e],hy⟩
    contradiction
  rintro ⟨l,h⟩
  exact ⟨-t,h,le_rfl,by linarith,by simp [tag,show -t ≠ t by linarith]⟩

theorem sum_located (w : Window) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i : Fin 3, ind (located t w i) =
      ind (w.hits t) + ind (w.has t) + ind (0 < t ∧ w.has (-t)) := by
  rw [Fin.sum_univ_three,located_interior,located_top w ht,located_bottom]

variable [FiniteDimensional ℝ E]

def slabLabel (hp : Poly P) (a : E →L[ℝ] ℝ) (t : ℝ) (x : slab P a t) :
    {z : Face P × Fin 3 // located t (profile hp a z.1) z.2} :=
  ⟨(faceAt hp.convex x.val x.property.1,tag t (a x.val)),
    a x.val,(profile_iff hp a _ _).mpr ⟨x.val,x.property.1,rfl,rfl⟩,
    x.property.2.1,x.property.2.2,rfl⟩

theorem slab_label_eq (t : ℝ) (x y : slab P a t) :
    least (slab P a t) x.val = least (slab P a t) y.val ↔
      slabLabel hp a t x = slabLabel hp a t y := by
  rw [slab_equal hp a x.property y.property]
  simp only [slabLabel,faceAt,Subtype.mk.injEq,Prod.mk.injEq]

theorem slab_onto (t : ℝ) : Function.Surjective (slabLabel hp a t) := by
  rintro ⟨⟨F,i⟩,y,h,l,u,e⟩
  obtain ⟨x,hx,ex,rfl⟩ := (profile_iff hp a F _).mp h
  exact ⟨⟨x,hx,l,u⟩,Subtype.ext (Prod.ext (Subtype.ext ex) e)⟩


variable [Fintype (Face P)]

theorem slab_count {t : ℝ} (ht : 0 ≤ t) :
    (Hull.ordinaryCount (slab P a t) : ℝ) =
    ∑ F : Face P, (ind ((profile hp a F).hits t) + ind ((profile hp a F).has t) +
       ind (0 < t ∧ (profile hp a F).has (-t))) := by
  rw [count_by_label (slab_convex hp a t) (slabLabel hp a t)
    (slab_label_eq hp a t) (slab_onto hp a t),card_ind,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun F _ => sum_located _ ht

theorem zero_count :
    (Hull.ordinaryCount (slab P a 0) : ℝ) = ∑ F : Face P, (profile hp a F).C := by
  rw [slab_count hp a le_rfl]
  have nh (w : Window) : ¬ w.hits 0 := by rintro ⟨_,l,u,_⟩; linarith
  simp [nh,Window.C]

theorem pos_count (sym : ∀ x ∈ P, -x ∈ P) {t : ℝ} (ht : 0 < t) :
    (Hull.ordinaryCount (slab P a t) : ℝ) =
      (∑ F : Face P, ind ((profile hp a F).hits t)) +
        2 * ∑ F : Face P, ind ((profile hp a F).has t) := by
  have e := (oppEquiv sym).sum_comp (fun F => ind ((profile hp a F).has t))
  simp only [profile_flip,Window.flip_has] at e
  rw [slab_count hp a ht.le]
  simp only [ht,true_and, Finset.sum_add_distrib,e]
  ring

end Kalai.Fiber

