module
public import ChaosF.Section5.Proofs.FutureMatrixActualData

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S3

/-- Uniform deterministic parameters for the full-horizon visit test,
with all time-window and scale restrictions enforced before choosing
the marks or the shell radius. -/
theorem future_matrix_uniform_setup (pad Cf h₀ A : ℝ) (hp : 0<pad) (hh₀ : 0<h₀) (hA : 1≤A) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N → ∀ r : ℝ,0<r → (N:ℝ)*scTau N*r^2≤1 →
    let h := scH N
    let τ := scTau N
    let d := scd N
    A*r≤d ∧ 2*(A*r)≤d/h ∧ h≤h₀ ∧ 4*τ<pad/2 ∧
    max 1 Cf*(4*τ)≤1/64 ∧ Cf*(h+2*τ)^2≤1/16 ∧ Cf*(2*τ)^2≤1/16 := by
  obtain ⟨Nr,hNr⟩ := future_enlarged_radius A hA
  let c := max 1 Cf
  have hc : 1≤c := le_max_left _ _
  let ε := min h₀ (min (pad/16) (1/(256*c)))
  have hε : 0<ε := lt_min hh₀ (lt_min (by positivity) (by positivity))
  obtain ⟨Nt,hNt⟩ := visit_tau_small ε hε
  refine ⟨max Nr Nt,?_⟩
  intro N hN h2 r hr hm
  obtain ⟨hh,hτ,hd,_,_,hhτ,_,_,hτ1,_,_,_,_⟩ := future_step_scales N h2
  have hR := hNr N (by omega) h2 r hr hm
  have ht := hNt N (by omega)
  have ht0 : scTau N≤h₀ := ht.trans (min_le_left _ _)
  have htp : scTau N≤pad/16 := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htc : scTau N≤1/(256*c) := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hct : c*scTau N≤1/256 := by
    have hx := (le_div_iff₀ (show 0<256*c by positivity)).mp htc
    nlinarith
  have ht1 : scTau N≤1/256 := (le_mul_of_one_le_left hτ.le hc).trans hct
  have hh1 : scH N≤1/2 := hhτ.trans (by linarith)
  have hrd : 2*(A*r)≤scd N/scH N := by
    apply (le_div_iff₀ hh).2
    have hAr : 0≤A*r := by positivity
    have hx := mul_le_mul_of_nonneg_left hh1 (show 0≤2*(A*r) by positivity)
    linarith
  have hC : Cf≤c := le_max_right _ _
  have hc0 : 0≤c := zero_le_one.trans hc
  have hτsq : scTau N^2≤scTau N := by nlinarith only [mul_nonneg hτ.le (sub_nonneg.mpr hτ1)]
  have hctsq : c*scTau N^2≤1/256 := (mul_le_mul_of_nonneg_left hτsq hc0).trans hct
  refine ⟨hR,hrd,hhτ.trans ht0,by linarith,by unfold c at hct; nlinarith,?_,?_⟩
  · have hx : (scH N+2*scTau N)^2≤9*scTau N^2 := by nlinarith only [pow_le_pow_left₀ (by positivity : 0≤scH N+2*scTau N) (show scH N+2*scTau N≤3*scTau N by linarith) 2]
    have hc' : Cf*(scH N+2*scTau N)^2≤c*(scH N+2*scTau N)^2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
    exact hc'.trans ((mul_le_mul_of_nonneg_left hx hc0).trans (by nlinarith only [hctsq]))
  · have hx := mul_le_mul_of_nonneg_right hC (sq_nonneg (2*scTau N))
    nlinarith only [hx,hctsq]

set_option maxHeartbeats 600000 in
/-- All five actual conditional moments are bounded by the common
polylogarithmic coefficient required by the weighted matrix test. -/
theorem future_matrix_uniform_data (T pad Cf cf A : ℝ) (hp : 0<pad) (hT : 0<T) (hcf : 0<cf) (hA : 1≤A) :
    ∃ D : ℝ,1≤D ∧ ∃ N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T → ∀ N≥N₀,2≤N →
      ∀ t₀∈Icc 0 T,∀ r : ℝ,0<r → (N:ℝ)*scTau N*r^2≤1 →
      let h := scH N
      let τ := scTau N
      let d := scd N
      let q := charge N
      let U := 20*logScale N^2
      let m := (N:ℝ)*τ*r^2
      let B₀ := q/(h*d^2)
      let L := D*logScale N^10
      FutureMatrixData (markLaw E.f t₀) (futureVisitMask E t₀ (2*τ) (A*r) U (d/h) U)
        (futureMatrixKernel E t₀ h d q) (q/d^3)
        (L*m/N) (L/N) (L*B₀/N) (L*m*B₀/N) (L*m*B₀^2/N) := by
  obtain ⟨C,D,h₀,hC,hD,hh₀,hdata⟩ := future_matrix_actual_data T pad Cf cf hp hT hcf
  obtain ⟨N₀,hN₀⟩ := future_matrix_uniform_setup pad Cf h₀ A hp hh₀ hA
  let D' := 1+C*240*A^2*21^4+4*D
  have hD' : 1≤D' := by unfold D'; linarith [show 0≤C*240*A^2*21^4 by positivity]
  refine ⟨D',hD',N₀,?_⟩
  intro E hE hET N hN h2 t₀ ht₀ r hr hm
  obtain ⟨hh,hτ,hd,hq,_,hhτ,hdh,hh1,hτ1,_,_,hB₀,_⟩ := future_step_scales N h2
  obtain ⟨hR,hrd,hh0,hpad,hs₁,hs₂,hs₃⟩ := hN₀ N hN h2 r hr hm
  obtain ⟨hU,hb,hb1,hdlog,K,hK,hKlog⟩ := future_step_bins N h2
  let h := scH N
  let τ := scTau N
  let d := scd N
  let q := charge N
  let U := 20*logScale N^2
  let m := (N:ℝ)*τ*r^2
  let B₀ := q/(h*d^2)
  let L := D'*logScale N^10
  let L₀ := C*(K:ℝ)*(2*τ)*(A*r)^2*(1+U)^4
  have hl := mid_logScale_one_le N h2
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hW (t : ℝ) (ht : t∈Icc (-(2*(2*τ))) (2*(2*τ))) : t₀+t∈paddedWindow T (pad/2) := by
    have hsmall : 4*τ<pad/2 := hpad
    exact ⟨by linarith [ht₀.1,ht.1],by linarith [ht₀.2,ht.2]⟩
  have hd1 : d≤1 := hdh.trans hh1
  have hdata' := hdata E hE hET t₀ ht₀ h (2*τ) (A*r) U d q U hh (by linarith) hh0 hd hd1 hq.le
    (by positivity) (zero_lt_one.trans_le hU) (hb1.trans hU) hrd hR hW (by linarith only [hs₁]) hs₂ hs₃ K hK
  change FutureMatrixData _ _ _ (q/d^3) (L*m/N) (L/N) (L*B₀/N) (L*m*B₀/N) (L*m*B₀^2/N)
  have hL : 0≤L := by unfold L; positivity
  have hm0 : 0≤m := by unfold m; positivity
  have hB0 : 0≤B₀ := by unfold B₀; positivity
  have hL₀ : L₀≤L*m/N := by
    have hU' : 1+U≤21*logScale N^2 := by unfold U; nlinarith
    have hpow := pow_le_pow_left₀ (by positivity : 0≤1+U) hU' 4
    calc
      _ ≤ C*(120*logScale N^2)*(2*τ)*(A*r)^2*(21*logScale N^2)^4 := by unfold L₀; gcongr
      _ = (C*240*A^2*21^4)*logScale N^10*τ*r^2 := by ring
      _ ≤ D'*logScale N^10*τ*r^2 := by gcongr; unfold D'; linarith
      _ = L*m/N := by unfold L m; field_simp
  have hD₁ : D*q*(1+|Real.log d|)≤L/N := by
    have hpow : logScale N≤logScale N^10 := le_self_pow₀ hl (by norm_num : 10≠0)
    have hlog : 1+|Real.log d|≤2*logScale N := by linarith
    calc
      _ ≤ D*q*(2*logScale N) := by gcongr
      _ ≤ D*q*(2*logScale N^10) := by gcongr
      _ ≤ _ := by unfold q charge L D'; rw [div_eq_mul_inv]; nlinarith [show 0≤C*240*A^2*21^4*logScale N^10*(N:ℝ)⁻¹ by positivity,show 0≤D*logScale N^10*(N:ℝ)⁻¹ by positivity]
  have hD₂ : D*(1+|Real.log d|)^2*q*B₀≤L*B₀/N := by
    have hlog : 1+|Real.log d|≤2*logScale N := by linarith
    have hpow : logScale N^2≤logScale N^10 := pow_le_pow_right₀ hl (by norm_num : 2≤10)
    calc
      _ ≤ D*(2*logScale N)^2*q*B₀ := by gcongr
      _ = 4*D*logScale N^2*q*B₀ := by ring
      _ ≤ 4*D*logScale N^10*q*B₀ := by gcongr
      _ ≤ _ := by
        have he : 4*D≤D' := by unfold D'; linarith [show 0≤C*240*A^2*21^4 by positivity]
        unfold L q charge
        rw [div_eq_mul_inv]
        calc
          _ ≤ D'*logScale N^10*(N:ℝ)⁻¹*B₀ := by gcongr
          _ = _ := by ring
  refine ⟨hdata'.Mpos,by positivity,by positivity,by positivity,by positivity,by positivity,
    hdata'.Jmeas,hdata'.Bmeas,hdata'.Jsym,hdata'.Bsym,hdata'.Jbound,hdata'.Bbound,?_,?_,?_,?_,?_⟩
  · intro x; exact (hdata'.Jmean x).trans hL₀
  · intro x; exact (hdata'.Bmean x).trans hD₁
  · intro x; exact (hdata'.Bsecond x).trans hD₂
  · intro x; exact (hdata'.mixed₁ x).trans ((mul_le_mul_of_nonneg_right hL₀ hB0).trans_eq (by ring))
  · intro x; exact (hdata'.mixed₂ x).trans ((mul_le_mul_of_nonneg_right hL₀ (sq_nonneg _)).trans_eq (by ring))
end ChaosF.Proofs
