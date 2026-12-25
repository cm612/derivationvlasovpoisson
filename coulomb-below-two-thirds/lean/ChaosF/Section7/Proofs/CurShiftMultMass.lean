module
public import ChaosF.Section7.Proofs.PthMultDwell
public import ChaosF.Section7.Proofs.SignedTubeMass
public import ChaosF.Section6.Proofs.DyadicRadii
public import ChaosF.Section6.Proofs.CoarseRelativeVelocity

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Conditional mass of the geometric multiplier witness, at a
single fixed launch mark. We use the full short forecast horizon
only for the third label, not for the fine current visit. -/
theorem cur_mult_witness_mass {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hpad : scTau N≤pad/2) (hsmall : Cf*scTau N^2≤1/16)
    (hRτ : scRf N≤scTau N) (hGτ : 64*scRf N*GG N≤scTau N)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (D : ℝ) (hD : 0≤D)
    (hμ : μ≤ENNReal.ofReal D • markLaw F.E.f s) (z : Phase) :
    μ {z' | ∃ t∈Icc F.α F.θ,
      let r := max (scRf N) ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖
      let u := max (r/scTau N) ‖(F.E.φ F.α s z).2-(F.E.φ F.α s z').2‖
      r*u≤64*scRf N*GG N ∧ u≤64*GG N}≤
      ENNReal.ofReal ((Real.logb 2 (scTau N/scRf N)+2)*
        (216*D*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*512^4)*
        (scTau N*scRf N^2*GG N^4)) := by
  classical
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N from by have := hF.two; omega)
  let τ := scTau N
  let R := scRf N
  let G := GG N
  have hτ : 0<τ := Real.rpow_pos_of_pos hn _
  have hR : 0<R := Real.rpow_pos_of_pos hn _
  have hG : 0<G := by unfold G GG gg gz charge; positivity
  have hCf := hF.env.data.C_pos.le
  have hwin : Icc F.α (F.α+τ)⊆paddedWindow F.E.T pad := by
    intro t ht
    exact ⟨by linarith [ht.1,hF.ok.start,hF.env.data.pad_pos],
      by linarith [ht.2,hF.ok.stop,hF.ok.order,hpad,hF.env.data.pad_pos]⟩
  have hs : s∈paddedWindow F.E.T pad := hwin ⟨hF.mem.1,by linarith [hF.mem.2,hF.ok.length]⟩
  obtain ⟨k,hk,hrange,hcover⟩ := dyadic_radii R τ hR hRτ
  let Y := fun j : ℕ=>min τ (R*2^j)
  let U := fun j : ℕ=>256*R*G/Y j
  let I := (Finset.range (k+1)).filter fun j=>Y j≤τ*U j
  let B := fun j : ℕ=>{z' : Phase | ∃ t∈Icc F.α (F.α+τ),
    ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖≤Y j ∧
      ‖(F.E.φ t s z).2-(F.E.φ t s z').2‖≤2*U j}
  have hY (j : ℕ) : R≤Y j := le_min hRτ (by exact le_mul_of_one_le_right hR.le (one_le_pow₀ (by norm_num)))
  have hU (j : ℕ) : 0<U j := by unfold U; have := hR.trans_le (hY j); positivity
  have hsub : {z' | ∃ t∈Icc F.α F.θ,
      let r := max R ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖
      let u := max (r/τ) ‖(F.E.φ F.α s z).2-(F.E.φ F.α s z').2‖
      r*u≤64*R*G ∧ u≤64*G}⊆⋃ j∈I,B j := by
    rintro z' ⟨t,ht,hb⟩
    let r := max R ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖
    let u := max (r/τ) ‖(F.E.φ F.α s z).2-(F.E.φ F.α s z').2‖
    have hr : 0<r := hR.trans_le (le_max_left _ _)
    have hu : 0<u := (div_pos hr hτ).trans_le (le_max_left _ _)
    have hru : r*u≤64*R*G := hb.1
    have hrsq : r^2≤64*R*G*τ := by
      have H := mul_le_mul_of_nonneg_left (show r/τ≤u from le_max_left _ _) hr.le
      have H' := H.trans hru
      rw [←mul_div_assoc,←sq] at H'
      exact (div_le_iff₀ hτ).mp H'
    have hGτ' : 64*R*G≤τ := hGτ
    have hrτ : r≤τ := by
      have H := hrsq.trans (mul_le_mul_of_nonneg_right hGτ' hτ.le)
      nlinarith
    obtain ⟨j,hj,hy,hgeom⟩ := hcover r hr.le hrτ
    change r≤Y j at hy
    have hy' : Y j≤2*r := (min_le_right _ _).trans (by rw [max_eq_right (show R≤r from le_max_left _ _)] at hgeom; exact hgeom)
    have hY0 := hR.trans_le (hY j)
    have hUle : u≤U j := by
      apply (le_div_iff₀ hY0).mpr
      calc
        u*Y j≤u*(2*r) := mul_le_mul_of_nonneg_left hy' hu.le
        _ ≤256*R*G := by nlinarith [hru,mul_nonneg hR.le hG.le]
    have hYr : Y j≤τ*U j := by
      have H := pow_le_pow_left₀ hY0.le hy' 2
      have H' : (Y j)^2≤256*R*G*τ := by nlinarith [H,hrsq]
      change Y j≤τ*(256*R*G/Y j)
      rw [←mul_div_assoc,le_div_iff₀ hY0]
      nlinarith
    have ht' : t∈Icc F.α (F.α+τ) := ⟨ht.1,by linarith [ht.2,hF.ok.length]⟩
    have hx : ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖≤Y j := (le_max_right _ _).trans hy
    have hv : ‖(F.E.φ F.α s z).2-(F.E.φ F.α s z').2‖≤U j := (le_max_right _ _).trans hUle
    have hscale : 2*Cf*τ*Y j≤U j/4 := by
      have H := mul_le_mul_of_nonneg_left hYr (show 0≤2*Cf*τ by positivity)
      have H' := mul_le_mul_of_nonneg_right (show Cf*τ^2≤1/16 from hsmall) (hU j).le
      nlinarith
    have hv' := coarse_slow_compare hF.env.data hF.env.flow hs hτ hwin
      (show Cf*τ^2≤1/8 from (show Cf*τ^2≤1/16 from hsmall).trans (by norm_num))
      z z' (Y j) (U j) hY0.le (hU j).le hscale t ht' hx hv
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hYr⟩,t,ht',hx,hv'⟩
  let C := 216*D*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)
  have hC : 0≤C := by unfold C; positivity [coarseMassK_nonneg Cf cf hCf]
  let M := C*512^4*(τ*R^2*G^4)
  have hM : 0≤M := by unfold M; positivity
  have hb (j : ℕ) (hj : j∈I) : μ (B j)≤ENNReal.ofReal M := by
    have hY0 := hR.trans_le (hY j)
    have hle : Y j≤τ*(2*U j) := (Finset.mem_filter.mp hj).2.trans (by nlinarith [mul_nonneg hτ.le (hU j).le])
    have H := signed_tube_mass hF.env.data hF.env.flow hs hwin
      (by rw [add_sub_cancel_left]; exact (show Cf*τ^2≤1/16 from hsmall).trans (by norm_num)) hY0 (by positivity : 0<2*U j)
      (by rwa [add_sub_cancel_left]) μ D hD hμ z
    change μ (B j)≤_ at H
    rw [add_sub_cancel_left] at H
    refine H.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ C*(τ*Y j^2*(2*U j)*(2*U j)^3) := by gcongr; exact min_le_right _ _
      _ = C*512^4*(τ*R^4*G^4/(Y j)^2) := by unfold U; field_simp; ring
      _ ≤ M := by
        unfold M
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (div_le_iff₀ (sq_pos_of_pos hY0)).mpr
        have H := pow_le_pow_left₀ hR.le (hY j) 2
        calc
          τ*R^4*G^4 = (τ*R^2*G^4)*R^2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left H (by positivity)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le I B).trans ?_)
  calc
    _ ≤ ∑ j∈I,ENNReal.ofReal M := Finset.sum_le_sum hb
    _ = ENNReal.ofReal ((I.card:ℝ)*M) := by rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (((k:ℝ)+1)*M) := by
      have H := Finset.card_filter_le (s:=Finset.range (k+1)) (p:=fun j=>Y j≤τ*U j)
      rw [Finset.card_range] at H
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast H) hM
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      exact (mul_le_mul_of_nonneg_right hk hM).trans_eq (by unfold M C τ R G; ring)

end ChaosF.Proofs
