import Kalai.FiberTilt

/-! Exact face count of an equal-height section of a Cartesian product. -/

noncomputable section
open scoped Classical
open Set
namespace Kalai.Fiber
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {P : Set E} {Q : Set G}
    (hp : Poly P) (hq : Poly Q) (a : E →L[ℝ] ℝ) (b : G →L[ℝ] ℝ)

/-- The two factors must have the same height. -/
def product (P : Set E) (Q : Set G) (a : E →L[ℝ] ℝ) (b : G →L[ℝ] ℝ) : Set (E × G) :=
  {x | x.1 ∈ P ∧ x.2 ∈ Q ∧ a x.1 = b x.2}

include hp hq in
theorem product_convex : Convex ℝ (product P Q a b) := by
  rintro x ⟨hx,hx',ex⟩ y ⟨hy,hy',ey⟩ u v hu hv h
  exact ⟨hp.convex hx hy hu hv h,hq.convex hx' hy' hu hv h,by simp [ex,ey]⟩

include hp hq in
theorem product_least {x y : E × G} (hx : x ∈ product P Q a b)
    (hy : y ∈ product P Q a b) :
    y ∈ least (product P Q a b) x ↔ y.1 ∈ least P x.1 ∧ y.2 ∈ least Q x.2 := by
  constructor
  · rintro ⟨h,t,ht,hm⟩
    exact ⟨⟨h.1,t,ht,hm.1⟩,⟨h.2.1,t,ht,hm.2.1⟩⟩
  rintro ⟨⟨_,s,hs,u⟩,⟨_,t,ht,v⟩⟩
  exact ⟨hy,min s t,lt_min hs ht,
    shrink hp.convex hx.1 u (lt_min hs ht) (min_le_left _ _),
    shrink hq.convex hx.2.1 v (lt_min hs ht) (min_le_right _ _),
    by simp [hx.2.2,hy.2.2]⟩

include hp hq in
theorem product_equal {x y : E × G} (hx : x ∈ product P Q a b)
    (hy : y ∈ product P Q a b) :
    least (product P Q a b) x = least (product P Q a b) y ↔
      least P x.1 = least P y.1 ∧ least Q x.2 = least Q y.2 := by
  rw [least_eq_iff (product_convex hp hq a b) hx hy,product_least hp hq a b hx hy,
    product_least hp hq a b hy hx, least_eq_iff hp.convex hx.1 hy.1,
    least_eq_iff hq.convex hx.2.1 hy.2.1]
  exact and_and_and_comm

def linked (hp : Poly P) (hq : Poly Q) (a : E →L[ℝ] ℝ) (b : G →L[ℝ] ℝ)
    (z : Face P × Face Q) : Prop := (profile hp a z.1).meets (profile hq b z.2)


variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]

def productLabel (hp : Poly P) (hq : Poly Q) (a : E →L[ℝ] ℝ) (b : G →L[ℝ] ℝ)
    (x : product P Q a b) : {z // linked hp hq a b z} :=
  ⟨(faceAt hp.convex x.val.1 x.property.1,faceAt hq.convex x.val.2 x.property.2.1),
    a x.val.1,(profile_iff hp a _ _).mpr ⟨x.val.1,x.property.1,rfl,rfl⟩,
    (profile_iff hq b _ _).mpr ⟨x.val.2,x.property.2.1,rfl,x.property.2.2.symm⟩⟩

theorem product_label_eq (x y : product P Q a b) :
    least (product P Q a b) x.val = least (product P Q a b) y.val ↔
      productLabel hp hq a b x = productLabel hp hq a b y := by
  rw [product_equal hp hq a b x.property y.property]
  simp only [productLabel,faceAt,Subtype.mk.injEq,Prod.mk.injEq]

theorem product_onto : Function.Surjective (productLabel hp hq a b) := by
  rintro ⟨⟨F,H⟩,t,l,r⟩
  obtain ⟨x,hx,e,g⟩ := (profile_iff hp a F _).mp l
  obtain ⟨y,hy,f,k⟩ := (profile_iff hq b H _).mp r
  exact ⟨⟨(x,y),hx,hy,g.trans k.symm⟩,Subtype.ext
    (Prod.ext (Subtype.ext e) (Subtype.ext f))⟩

/-- Face pairs are counted with multiplicity, even if their heights coincide. -/
theorem product_count [Fintype (Face P)] [Fintype (Face Q)] :
    (Hull.ordinaryCount (product P Q a b) : ℝ) =
      ∑ F : Face P, ∑ H : Face Q, ind ((profile hp a F).meets (profile hq b H)) := by
  rw [count_by_label (product_convex hp hq a b) (productLabel hp hq a b)
    (product_label_eq hp hq a b) (product_onto hp hq a b),card_ind,Fintype.sum_prod_type]
  rfl

end Kalai.Fiber

