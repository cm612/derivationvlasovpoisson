module
public import ChaosF.Section5.Proofs.FuturePointwiseAssembly

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5

/-- Quantitative assembly once the constant-weight estimate, the
three hit-cost estimates, and the pointwise comparison hold on a
common retained list. The coefficient is independent of the marks. -/
theorem future_weighted_step {N : ℕ} (hN : 2≤N) (S : Finset (Fin N))
    (W : Fin N→Fin N→ℝ) (Err Miss Ext Int : Fin N→ℝ) (Hit : Fin N→Fin N→Prop)
    (m Cw Cp Cu Cm Ce Ci U M X R : ℝ)
    (hm : 0≤m) (hCw : 0≤Cw) (hCp : 0≤Cp)
    (hU : 0≤U) (hM : 0≤M) (hX : 0≤X) (hR : 0≤R)
    (hE : ∀ i∈S,0≤Err i)
    (hW : ∀ i∈S,∀ j∈S.erase i,W i j≤m/N+(if Hit i j then Cw else 0))
    (hPoint : ∀ i∈S,Err i≤Cp*(Miss i+Ext i+Int i))
    (hSum : ∑ i∈S,Err i≤Cu*U)
    (hMiss : (∑ i∈S,∑ j∈(S.erase i).filter (Hit i),Miss i)≤Cm*M)
    (hExt : (∑ i∈S,∑ j∈(S.erase i).filter (Hit i),Ext i)≤Ce*X)
    (hInt : (∑ i∈S,∑ j∈(S.erase i).filter (Hit i),Int i)≤Ci*R) :
    (∑ i∈S,∑ j∈S.erase i,W i j*Err i)≤
      (max 0 Cu+Cw*Cp*(max 0 Cm+max 0 Ce+max 0 Ci))*(m*U+M+X+R) := by
  have hw := future_weight_sum hN S W Err Hit m Cw hm hCw hE hW
  have hp := future_visit_pointwise_sum S Hit Err Miss Ext Int Cp hCp hPoint
  have hb := add_le_add (add_le_add hMiss hExt) hInt
  have hh := add_le_add (mul_le_mul_of_nonneg_left hSum hm)
    (mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left hb hCp)) hCw)
  refine hw.trans (hh.trans ?_)
  have hc : 0≤Cw*Cp := mul_nonneg hCw hCp
  have hu : Cu≤max 0 Cu := le_max_right _ _
  have hcm : Cm≤max 0 Cm := le_max_right _ _
  have hce : Ce≤max 0 Ce := le_max_right _ _
  have hci : Ci≤max 0 Ci := le_max_right _ _
  have h1 := mul_le_mul_of_nonneg_right hu (mul_nonneg hm hU)
  have h2 := mul_le_mul_of_nonneg_right hcm (mul_nonneg hc hM)
  have h3 := mul_le_mul_of_nonneg_right hce (mul_nonneg hc hX)
  have h4 := mul_le_mul_of_nonneg_right hci (mul_nonneg hc hR)
  have hu' : 0≤max 0 Cu := le_max_left _ _
  have hm' : 0≤max 0 Cm := le_max_left _ _
  have he' : 0≤max 0 Ce := le_max_left _ _
  have hi' : 0≤max 0 Ci := le_max_left _ _
  have B : ∀ v : ℝ,0≤v → max 0 Cu*v≤(max 0 Cu+Cw*Cp*(max 0 Cm+max 0 Ce+max 0 Ci))*v := by
    intro v hv
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hc (by positivity))) hv
  have BM : ∀ v : ℝ,0≤v → Cw*Cp*max 0 Cm*v≤(max 0 Cu+Cw*Cp*(max 0 Cm+max 0 Ce+max 0 Ci))*v := by
    intro v hv
    apply mul_le_mul_of_nonneg_right _ hv
    have h := mul_le_mul_of_nonneg_left (show max 0 Cm≤max 0 Cm+max 0 Ce+max 0 Ci by linarith) hc
    linarith
  have BE : ∀ v : ℝ,0≤v → Cw*Cp*max 0 Ce*v≤(max 0 Cu+Cw*Cp*(max 0 Cm+max 0 Ce+max 0 Ci))*v := by
    intro v hv
    apply mul_le_mul_of_nonneg_right _ hv
    have h := mul_le_mul_of_nonneg_left (show max 0 Ce≤max 0 Cm+max 0 Ce+max 0 Ci by linarith) hc
    linarith
  have BI : ∀ v : ℝ,0≤v → Cw*Cp*max 0 Ci*v≤(max 0 Cu+Cw*Cp*(max 0 Cm+max 0 Ce+max 0 Ci))*v := by
    intro v hv
    apply mul_le_mul_of_nonneg_right _ hv
    have h := mul_le_mul_of_nonneg_left (show max 0 Ci≤max 0 Cm+max 0 Ce+max 0 Ci by linarith) hc
    linarith
  calc
    _ ≤ max 0 Cu*(m*U)+Cw*Cp*max 0 Cm*M+Cw*Cp*max 0 Ce*X+Cw*Cp*max 0 Ci*R := by nlinarith
    _ ≤ _ := by
      have hh := add_le_add (add_le_add (add_le_add (B _ (mul_nonneg hm hU)) (BM _ hM)) (BE _ hX)) (BI _ hR)
      convert hh using 1 <;> ring

/-- The radius enlargement used by the visit mask costs at most A²
in the internal price scale, including the small-radius tail. -/
theorem future_enlarged_internal_scale (N : ℕ) (hN : 2≤N) (A r : ℝ) (hA : 1≤A) (hr : 0≤r) :
    S4.aStep N*(scH N*((N:ℝ)*scTau N*(A*r)^2)+A*r)≤
      A^2*(S4.aStep N*(scH N*((N:ℝ)*scTau N*r^2)+r)) := by
  have hAs := zero_le_one.trans (future_aStep_lower N hN).1
  have hAr : A*r≤A^2*r := mul_le_mul_of_nonneg_right (by nlinarith) hr
  have he : scH N*((N:ℝ)*scTau N*(A*r)^2)=A^2*(scH N*((N:ℝ)*scTau N*r^2)) := by ring
  rw [he]
  calc
    _ ≤ S4.aStep N*(A^2*(scH N*((N:ℝ)*scTau N*r^2))+A^2*r) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hAr _) hAs
    _ = _ := by ring

end ChaosF.Proofs
