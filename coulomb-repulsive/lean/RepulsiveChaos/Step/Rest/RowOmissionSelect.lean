module
public import RepulsiveChaos.Step.Rest.IntegratedRowSelection
public import RepulsiveChaos.Step.Rest.PreGeometryPacking

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Threshold selection for a single physical/reference array, given packing
on the retained list and the exceptional-time product estimate. -/
theorem row_omission_select {N : ℕ} (s : PhysicalStep N) (Y : ℝ → Config N)
    (hY : ContinuousOn Y (Icc s.a s.b)) (hab : s.a≤s.b) (hlen : s.b-s.a≤spacingD N)
    (hd : 0<stepSide s.tuning N) (S : Finset (Fin N))
    (C Cp κ : ℝ) (K Kp : ℕ) (hC : 0<C) (hCp : 0<Cp) (hκ : 0<κ)
    (hκeq : charge N/(stepSide s.tuning N)^3=κ)
    (hcol : ∀ t∈Icc s.a s.b,∀ j : Fin N, (∑ i∈S.filter (fun i => i≠j),charge N/
        (max (stepSide s.tuning N) (pairDist (Y t) i j))^3)≤Cp*logScale N^Kp)
    (hbad : volume {t∈Icc s.a s.b | ¬InverseCubeGood s.δ (stepSide s.tuning N) C K (Y t)}≤
      ENNReal.ofReal (Real.exp (-likelihoodScale s.δ N)))
    (hN : 2≤N) (hp : 1≤likelihoodScale s.δ N)
    (hpoly : (N:ℝ)^2*Real.exp (-likelihoodScale s.δ N)≤spacingD N) :
    ∃ R : Finset (Fin N), (R.card:ℝ)≤likelihoodScale s.δ N ∧
      ∀ i∈S, i∉R →
        IntegrableOn (fun t => inverseCubeRow s Y t i) (Icc s.a s.b) volume ∧
        (∫ t in Icc s.a s.b,inverseCubeRow s Y t i)≤
          2*(1+κ*C+C*Cp+κ)*spacingD N*logScale N^(K+Kp) := by
  let L := logScale N
  let D := spacingD N
  let p := likelihoodScale s.δ N
  let Q := 1+κ*C+C*Cp+κ
  let T := 2*Q*D*L^(K+Kp)
  let R := S.filter (fun i => T < ∫ t in Icc s.a s.b,inverseCubeRow s Y t i)
  have hL : 1≤L := step_logScale_one_le hN
  have hD : 0<D := spacingD_pos (by omega)
  have hQ : 0<Q := by unfold Q; positivity
  have hLpow : 0<L^(K+Kp) := pow_pos (by linarith) _
  have hcol' (t : ℝ) (ht : t∈Icc s.a s.b) (j : Fin N) :
      (∑ i∈R.filter (fun i => i≠j),charge N/(max (stepSide s.tuning N) (pairDist (Y t) i j))^3)≤Cp*L^Kp := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => by unfold charge;positivity)).trans (hcol t ht j)
    intro i hi; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1,(Finset.mem_filter.mp hi).2⟩
  have hsum := integrated_packed_rows s Y hY hab hlen hd R C (Cp*L^Kp) K hC.le (by positivity)
    hcol' hbad hN hp hpoly
  rw [hκeq] at hsum
  have hlower : (R.card:ℝ)*T≤∑ i∈R,∫ t in Icc s.a s.b,inverseCubeRow s Y t i := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
  have hsum' : (R.card:ℝ)*T≤D*(Q*L^(K+Kp)*((R.card:ℝ)+p)) := by
    refine hlower.trans (hsum.trans ?_)
    have hLK : L^K≤L^(K+Kp) := pow_le_pow_right₀ hL (by omega)
    have hLKp : L^K*L^Kp=L^(K+Kp) := (pow_add _ _ _).symm
    have hQκ : κ*C≤Q := by unfold Q; nlinarith
    have hQC : C*Cp+κ≤Q := by unfold Q; nlinarith
    have h₁ : (R.card:ℝ)*κ*(C*L^K)≤(R.card:ℝ)*Q*L^(K+Kp) := by
      calc
        _ ≤ (R.card:ℝ)*κ*(C*L^(K+Kp)) := by gcongr
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hQκ (show 0≤(R.card:ℝ)*L^(K+Kp) by positivity)]
    have h₂ : (C*p*L^K)*(Cp*L^Kp)+κ≤p*Q*L^(K+Kp) := by
      have he : C*p*L^K*(Cp*L^Kp) = (C*Cp)*(p*L^(K+Kp)) := by rw [← hLKp];ring
      rw [he]
      have hpp : 1≤p*L^(K+Kp) := one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ hL)
      nlinarith [mul_le_mul_of_nonneg_left hpp hκ.le,mul_le_mul_of_nonneg_right hQC (show 0≤p*L^(K+Kp) by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hD.le]
  have hR : (R.card:ℝ)≤p := by
    by_contra! hh
    have hpos : 0<((R.card:ℝ)-p)*(D*Q*L^(K+Kp)) := mul_pos (sub_pos.mpr hh) (by positivity)
    unfold T at hsum'
    nlinarith
  refine ⟨R,hR,?_⟩
  intro i hi hnot
  refine ⟨(inverseCubeRow_continuousOn s Y hY hd i).integrableOn_compact isCompact_Icc,?_⟩
  exact le_of_not_gt fun h => hnot (Finset.mem_filter.mpr ⟨hi,h⟩)

end RepulsiveChaos.StepRest
