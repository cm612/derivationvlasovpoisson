module
public import RepulsiveChaos.Step.Rest.ReferenceBadLength
public import RepulsiveChaos.Step.Rest.PreGeometryPath

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Finite deterministic mesh of a short interval, including its endpoints,
with cost proportional to length divided by mesh size. -/
theorem price_mesh (a b h : ℝ) (hab : a≤b) (hh : 0<h) :
    ∃ times : Finset ℝ, (∀ t∈times,t∈Icc a b) ∧
      (times.card:ℝ)≤(b-a)/h+2 ∧
      ∀ t∈Icc a b, ∃ v∈times, |t-v|≤h := by
  let n := ⌊(b-a)/h⌋₊
  let times := (Finset.range (n+1)).image (fun k : ℕ => a+(k:ℝ)*h)
  have hn : (n:ℝ)≤(b-a)/h := Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hh.le)
  refine ⟨times,?_,?_,?_⟩
  · intro t ht
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ht
    have hk' : (k:ℝ)≤n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkb := (le_div_iff₀ hh).mp (hk'.trans hn)
    exact ⟨by linarith [show 0≤(k:ℝ)*h by positivity],by linarith⟩
  · have hc : (times.card:ℝ)≤n+1 := by exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_range _))
    linarith
  · intro t ht
    let k := ⌊(t-a)/h⌋₊
    have hk : (k:ℝ)≤(t-a)/h := Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) hh.le)
    have hk' : (t-a)/h<(k:ℝ)+1 := Nat.lt_floor_add_one _
    have hkn : k≤n := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [ht.2]) hh.le)
    refine ⟨a+k*h,Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hkn),rfl⟩,?_⟩
    have h₁ := (le_div_iff₀ hh).mp hk
    have h₂ := (div_lt_iff₀ hh).mp hk'
    exact abs_le.mpr ⟨by linarith,by nlinarith⟩

/-- Relative reference velocity stays within twice the dyadic velocity scale.
The absolute field bound suffices because the lowest velocity scale is
core/D = N^δ D. No bound on individual velocities is used. -/
theorem pair_reference_speed_cap {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : TransportsReference T pad f φ) (a b l D u : ℝ)
    (ha : a∈Icc 0 T) (hb : b∈Icc a T) (hl : l∈Icc a b)
    (hD : b-a≤D) (hu : 2*Cd*D≤u) (z z' : Phase) (hstart : ‖z.2-z'.2‖≤u)
    (t : ℝ) (ht : t∈Icc a b) :
    ‖(φ t l z).2-(φ t l z').2‖≤2*u := by
  let W := fun v => (φ v l z).2-(φ v l z').2
  let G := fun v => E f v (φ v l z).1-E f v (φ v l z').1
  have hpad (v : ℝ) (hv : v∈Icc a b) : v∈paddedWindow T pad :=
    stop_padded hf ⟨ha.1.trans hv.1,hv.2.trans hb.2⟩
  have hder (v : ℝ) (hv : v∈Icc a b) : HasDerivAt W (G v) v :=
    ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hφ.1.deriv l (hpad l hl) v (hpad v hv) z)).sub
    ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hφ.1.deriv l (hpad l hl) v (hpad v hv) z'))
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f:=W) (C:=2*Cd)
    (fun v hv => (hder v hv).differentiableAt)
    (fun v hv => by rw [(hder v hv).deriv];unfold G
                    exact (norm_sub_le _ _).trans (by linarith [E_norm_le hf (hpad v hv) (φ v l z).1,E_norm_le hf (hpad v hv) (φ v l z').1]))
    (convex_Icc a b) hl ht
  rw [Real.norm_eq_abs] at hmv
  have habs : |t-l|≤b-a := abs_le.mpr ⟨by linarith [hl.2,ht.1],by linarith [hl.1,ht.2]⟩
  have hchange := hmv.trans ((mul_le_mul_of_nonneg_left (habs.trans hD) (by have := hf.C_pos;positivity)).trans hu)
  have hself : W l=z.2-z'.2 := by unfold W;rw [hφ.1.self l (hpad l hl),hφ.1.self l (hpad l hl)]
  rw [hself] at hchange
  have he : W t=(z.2-z'.2)+(W t-(z.2-z'.2)) := by abel
  change ‖W t‖≤_
  rw [he]
  exact (norm_add_le _ _).trans (by linarith)

/-- Relative positional visit implies a near-position and near-velocity
test at one of the deterministic mesh nodes. -/
theorem reference_pair_mesh_visit {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : TransportsReference T pad f φ) (a b l D r u : ℝ)
    (ha : a∈Icc 0 T) (hb : b∈Icc a T) (hl : l∈Icc a b)
    (hD : b-a≤D) (hDp : 0<D) (hr : 0<r) (hu : 0<u) (hur : r≤2*D*u)
    (hsmall : 2*Cd*D≤u) :
    ∃ times : Finset ℝ, (∀ t∈times,t∈Icc a b) ∧ (times.card:ℝ)≤6*D*u/r ∧
      ∀ z z' : Phase, ‖z.2-z'.2‖≤u →
      (∃ t∈Icc a b, ‖(φ t l z).1-(φ t l z').1‖≤r) →
      ∃ v∈times, ‖(φ v l z).1-(φ v l z').1‖≤2*r ∧ ‖(φ v l z).2-(φ v l z').2‖≤2*u := by
  obtain ⟨times,htimes,hcard,hgrid⟩ := price_mesh a b (r/(2*u)) hb.1 (by positivity)
  refine ⟨times,htimes,?_,?_⟩
  · refine hcard.trans ?_
    have hlen := div_le_div_of_nonneg_right hD (by positivity : 0≤r/(2*u))
    have h1 : (b-a)/(r/(2*u))≤2*D*u/r := by
      calc _ ≤ D/(r/(2*u)) := hlen
        _ = _ := by field_simp
    have h2 : 2≤4*D*u/r := (le_div_iff₀ hr).mpr (by linarith)
    calc _ ≤ 2*D*u/r+4*D*u/r := add_le_add h1 h2
      _ = _ := by ring
  · intro z z' hstart ⟨t,ht,hvisit⟩
    obtain ⟨v,hv,hvt⟩ := hgrid t ht
    have hv' := htimes v hv
    have hspeed (w : ℝ) (hw : w∈Icc a b) :=
      pair_reference_speed_cap hf hφ a b l D u ha hb hl hD hsmall z z' hstart w hw
    let X := fun w => (φ w l z).1-(φ w l z').1
    let W := fun w => (φ w l z).2-(φ w l z').2
    have hpad (w : ℝ) (hw : w∈Icc a b) := stop_padded hf ⟨ha.1.trans hw.1,hw.2.trans hb.2⟩
    have hder (w : ℝ) (hw : w∈Icc a b) : HasDerivAt X (W w) w :=
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt w (hφ.1.deriv l (hpad l hl) w (hpad w hw) z)).sub
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt w (hφ.1.deriv l (hpad l hl) w (hpad w hw) z'))
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f:=X) (C:=2*u)
      (fun w hw => (hder w hw).differentiableAt)
      (fun w hw => by rw [(hder w hw).deriv];exact hspeed w hw)
      (convex_Icc a b) ht hv'
    rw [Real.norm_eq_abs,abs_sub_comm] at hmv
    have he : (2*u)*(r/(2*u))=r := by field_simp
    have hmv' := hmv.trans ((mul_le_mul_of_nonneg_left hvt (by positivity)).trans_eq he)
    refine ⟨v,hv,?_,hspeed v hv'⟩
    have hX : X v=X t+(X v-X t) := by abel
    change ‖X v‖≤2*r
    rw [hX]
    exact (norm_add_le _ _).trans (by linarith)

end RepulsiveChaos.StepRest
