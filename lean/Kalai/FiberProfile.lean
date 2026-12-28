import Kalai.FiberFace
import Kalai.FiberCount

/-! The height record of each face. Its endpoints are attained exactly
when its height is constant. -/

noncomputable section
open scoped Classical
open Set
namespace Kalai.Fiber
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hp : Poly P) (a : E →L[ℝ] ℝ) (F : Face P)

structure RangeOf (w : Window) : Prop where
  low : ∃ x ∈ F.val, a x = w.lo
  high : ∃ x ∈ F.val, a x = w.hi
  mem : ∀ x ∈ F.val, w.lo ≤ a x ∧ a x ≤ w.hi

include hp in
theorem exists_range : ∃ w, RangeOf a F w := by
  obtain ⟨x,hx,min⟩ := (hp.compact F).exists_isMinOn F.property.1 a.continuous.continuousOn
  obtain ⟨y,hy,max⟩ := (hp.compact F).exists_isMaxOn F.property.1 a.continuous.continuousOn
  exact ⟨⟨a x,a y,min hy⟩,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,fun _ h => ⟨min h,max h⟩⟩

def profile (hp : Poly P) (a : E →L[ℝ] ℝ) (F : Face P) : Window :=
  (exists_range hp a F).choose

include hp in
theorem profile_spec : RangeOf a F (profile hp a F) :=
  (exists_range hp a F).choose_spec

theorem range_unique {u v : Window} (hu : RangeOf a F u) (hv : RangeOf a F v) : u = v := by
  obtain ⟨x,hx,ex⟩ := hu.low
  obtain ⟨y,hy,ey⟩ := hu.high
  obtain ⟨r,hr,er⟩ := hv.low
  obtain ⟨s,hs,es⟩ := hv.high
  have l := ((hu.mem r hr).1.trans_eq er).antisymm ((hv.mem x hx).1.trans_eq ex)
  have h := (ey.symm.trans_le (hv.mem y hy).2).antisymm (es.symm.trans_le (hu.mem s hs).2)
  cases u
  cases v
  congr

def represented (t : ℝ) := ∃ x ∈ P, least P x = F.val ∧ a x = t

include hp in
theorem represented_segment {x y : E} {t : ℝ} (hx : x ∈ P)
    (e : least P x = F.val) (hy : y ∈ F.val)
    (ht : t ∈ openSegment ℝ (a x) (a y)) : represented a F t := by
  have g : t ∈ a.toLinearMap.toAffineMap '' openSegment ℝ x y := by
    rw [image_openSegment]
    exact ht
  obtain ⟨z,hz,rfl⟩ := g
  exact ⟨z,hp.convex.openSegment_subset hx (F.property.2.2.subset hy) hz,
    (least_segment hp.convex (e.symm ▸ hy) hx hz).trans e,rfl⟩


theorem beyond {x y : E} (hx : x ∈ F.val) (hy : y ∈ P) {t : ℝ}
    (ht : 0 < t) (hm : t • (x-y) + x ∈ P) : t • (x-y) + x ∈ F.val := by
  apply F.property.2.2.right_mem_of_mem_openSegment hy hm hx
  refine ⟨t/(1+t),1/(1+t),by positivity,by positivity,?_,?_⟩
  · rw [← add_div,add_comm,div_self (by positivity)]
  rw [div_eq_inv_mul,div_eq_inv_mul,mul_smul,mul_smul,← smul_add,
    one_smul,show t • y + (t • (x-y) + x) = (1+t) • x by module,
    inv_smul_smul₀ (by positivity)]

theorem RangeOf.has {w : Window} (hw : RangeOf a F w)
    {t : ℝ} (ht : represented a F t) : w.has t := by
  obtain ⟨x,hx,e,rfl⟩ := ht
  have xf : x ∈ F.val := e ▸ self_least hx
  obtain ⟨u,hu,eu⟩ := hw.low
  obtain ⟨v,hv,ev⟩ := hw.high
  have l := hw.mem x xf
  rcases w.valid.eq_or_lt with h|h
  · exact Or.inl ⟨by linarith,by linarith⟩
  right
  obtain ⟨hp,r,hr,hm⟩ := show v ∈ least P x from e.symm ▸ hv
  obtain ⟨hp',s,hs,hn⟩ := show u ∈ least P x from e.symm ▸ hu
  have ml := (hw.mem _ (beyond F xf hp hr hm)).1
  have mh := (hw.mem _ (beyond F xf hp' hs hn)).2
  simp only [map_add,map_smul,map_sub,smul_eq_mul,eu,ev] at ml mh
  constructor
  · exact l.1.lt_of_ne fun he => by
      rw [← he] at ml
      linarith [mul_neg_of_pos_of_neg hr (sub_neg.mpr h)]
  · exact l.2.lt_of_ne fun he => by
      rw [he] at mh
      linarith [mul_pos hs (sub_pos.mpr h)]

variable [FiniteDimensional ℝ E]

include hp in
theorem profile_iff (t : ℝ) : (profile hp a F).has t ↔ represented a F t := by
  have w := profile_spec hp a F
  refine ⟨?_,RangeOf.has a F w⟩
  intro h
  obtain ⟨x,hx,e⟩ := F.witness
  have xx := w.mem x (e ▸ self_least hx)
  rcases h with h|h
  · exact ⟨x,hx,e,by linarith [h.1,h.2]⟩
  rcases lt_trichotomy (a x) t with j|j|j
  · obtain ⟨y,hy,ey⟩ := w.high
    apply represented_segment hp a F hx e hy
    rw [ey,openSegment_eq_Ioo (j.trans h.2)]
    exact ⟨j,h.2⟩
  · exact ⟨x,hx,e,j⟩
  obtain ⟨y,hy,ey⟩ := w.low
  apply represented_segment hp a F hx e hy
  rw [ey,openSegment_symm,openSegment_eq_Ioo (h.1.trans j)]
  exact ⟨h.1,j⟩


end Kalai.Fiber

namespace Kalai.Fiber
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
  (sym : ∀ x ∈ P, -x ∈ P)

def opposite (sym : ∀ x ∈ P, -x ∈ P) (F : Face P) : Face P := by
  refine ⟨{x | -x ∈ F.val},?_,?_,?_⟩
  · obtain ⟨x,hx⟩ := F.property.1
    exact ⟨-x,show - -x ∈ F.val by simpa⟩
  · intro x hx y hy a b ha hb he
    change -(a • x + b • y) ∈ F.val
    simpa only [smul_neg, ← neg_add] using F.property.2.1
      (show -x ∈ F.val from hx) (show -y ∈ F.val from hy) ha hb he
  refine ⟨fun x hx => ?_,?_⟩
  · simpa using sym _ (F.property.2.2.subset (show -x ∈ F.val from hx))
  rintro x hx y hy z hz ⟨a,b,ha,hb,he,rfl⟩
  exact F.property.2.2.left_mem_of_mem_openSegment (sym x hx) (sym y hy)
    (show -(a • x + b • y) ∈ F.val from hz) ⟨a,b,ha,hb,he,by simp only [smul_neg,← neg_add]⟩

def oppEquiv (sym : ∀ x ∈ P, -x ∈ P) : Face P ≃ Face P :=
  Function.Involutive.toPerm (opposite sym) fun F => Subtype.ext (by
    ext x
    change - -x ∈ F.val ↔ _
    rw [neg_neg])

include sym in
theorem profile_flip (hp : Poly P) (a : E →L[ℝ] ℝ) (F : Face P) :
    profile hp a (oppEquiv sym F) = (profile hp a F).flip := by
  apply range_unique a _ (profile_spec hp a _)
  have h := profile_spec hp a F
  constructor
  · obtain ⟨x,hx,ex⟩ := h.high
    exact ⟨-x,show - -x ∈ F.val by simpa,by simp [Window.flip,ex]⟩
  · obtain ⟨x,hx,ex⟩ := h.low
    exact ⟨-x,show - -x ∈ F.val by simpa,by simp [Window.flip,ex]⟩
  intro x hx
  have g := h.mem (-x) hx
  simp only [map_neg] at g
  simp only [Window.flip]
  constructor <;> linarith

end Kalai.Fiber

