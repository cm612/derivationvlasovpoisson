module

public import RieszChaos.ProofsB.Mid.MidSourcePoly

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Filter Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The actual shrinking N9 threshold, positive even at N=0. -/
noncomputable def midCutoffLam (δ : ℝ) (N : ℕ) : ℝ :=
  ((max N 1 : ℕ):ℝ)^(-δ/8)

theorem midCutoffLam_pos (δ : ℝ) (N : ℕ) : 0 < midCutoffLam δ N := by
  unfold midCutoffLam
  exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < max N 1 by omega)) _

/-- Uniform error purely from truncation. The actual second rows b,w
and z₂ can have arbitrary N^η losses, encoded by the three star
bounds. The P-event has every polynomial rate. The frozen scale
relations leave a positive margin δ/2 after the threshold loss. -/
theorem mid_uniform_tail_budget {K : Set ℝ} {sc : ℝ → MidScales}
    (h : ShellMidScaleData K sc) (T : ℝ)
    (b w z₂ pTail : ℝ → ℕ → ℝ → ℝ)
    (hb0 : ∀ z N s,0 ≤ b z N s) (hw0 : ∀ z N s,0 ≤ w z N s) (hz0 : ∀ z N s,0 ≤ z₂ z N s)
    (hB : UniformShellTimeStarBound K T b (fun z N=>midSourceB (sc z) N))
    (hW : UniformShellTimeStarBound K T w (fun z N=>midTNormScale (sc z) N))
    (hZ : UniformShellTimeStarBound K T z₂ (fun z N=>(sc z).L N*midU (sc z) N))
    (hP : ∀ a : ℝ,0<a → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      pTail z N s ≤ C*(N:ℝ)^(-a)) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      (b z N s+w z N s)*Real.sqrt (pTail z N s)+
        (if midSourceB (sc z) N ≤ midSourceT (sc z) N then b z N s else w z N s)*
          (2*z₂ z N s/midCutoffLam h.delta N)
       ≤  C*(N:ℝ)^(-h.delta/2)*(sc z).H N := by
  let η := h.delta/8
  have hη : 0<η := by unfold η; linarith [h.delta_pos]
  obtain ⟨Cb,hCb,HB⟩ := hB η hη
  obtain ⟨Cw,hCw,HW⟩ := hW η hη
  obtain ⟨Cz,hCz,HZ⟩ := hZ η hη
  obtain ⟨A,hA,HA⟩ := mid_uniform_source_poly h
  obtain ⟨Cp,hCp,HP⟩ := hP (2*(A+h.delta+1)) (by linarith [h.delta_pos])
  obtain ⟨Cq,hCq,Hq⟩ := mid_uniform_cutoff_budget h
  let C := (Cb+2*Cw)*Real.sqrt Cp+2*(Cb+Cw)*Cz*Cq^2
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [HB,HW,HZ,HA,HP,Hq,h.positive_lengths,h.H_ge_one,eventually_ge_atTop (1:ℕ)] with
    N hb hw hz ha hp hq hpos hH hN z hzK s hs
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0<(N:ℝ) := by linarith
  have hNη : 0<(N:ℝ)^η := Real.rpow_pos_of_pos hn0 _
  have hδ := h.delta_pos
  have hU0 := (hq z hzK).1
  have hL := (hpos z hzK).2.2.2.2.1
  have hH1 := hH z hzK
  obtain ⟨hBs,hWs,hBpoly,hWpoly⟩ := ha z hzK
  have hB' : b z N s ≤ Cb*(N:ℝ)^η*midSourceB (sc z) N := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hb0 z N s),abs_of_nonneg hBs] using hb z hzK s hs
  have hW' : w z N s ≤ Cw*(N:ℝ)^η*midTNormScale (sc z) N := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hw0 z N s),abs_of_nonneg hWs] using hw z hzK s hs
  have hZ' : z₂ z N s ≤ Cz*(N:ℝ)^η*((sc z).L N*midU (sc z) N) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hz0 z N s),abs_of_nonneg (mul_nonneg hL.le hU0)] using hz z hzK s hs
  have hBw : b z N s+w z N s ≤ (Cb+2*Cw)*(N:ℝ)^(η+A) := by
    rw [Real.rpow_add hn0]
    have H1 := hB'.trans (mul_le_mul_of_nonneg_left hBpoly (by positivity : 0 ≤ Cb*(N:ℝ)^η))
    have H2 := hW'.trans (mul_le_mul_of_nonneg_left hWpoly (by positivity : 0 ≤ Cw*(N:ℝ)^η))
    exact (add_le_add H1 H2).trans_eq (by ring)
  have hP' : Real.sqrt (pTail z N s) ≤ Real.sqrt Cp*(N:ℝ)^(-(A+h.delta+1)) := by
    have H := Real.sqrt_le_sqrt (hp z hzK s hs)
    have heq : Real.sqrt ((N:ℝ)^(-(2*(A+h.delta+1))))=(N:ℝ)^(-(A+h.delta+1)) := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hn0.le]
      congr 1; ring
    rw [Real.sqrt_mul hCp,heq] at H
    exact H
  have hPerr : (b z N s+w z N s)*Real.sqrt (pTail z N s) ≤
      (Cb+2*Cw)*Real.sqrt Cp*(N:ℝ)^(-h.delta/2)*(sc z).H N := by
    refine (mul_le_mul hBw hP' (Real.sqrt_nonneg _) (by positivity)).trans ?_
    rw [show (Cb+2*Cw)*(N:ℝ)^(η+A)*(Real.sqrt Cp*(N:ℝ)^(-(A+h.delta+1)))=
        (Cb+2*Cw)*Real.sqrt Cp*((N:ℝ)^(η+A)*(N:ℝ)^(-(A+h.delta+1))) by ring,
      ←Real.rpow_add hn0]
    have hpow := Real.rpow_le_rpow_of_exponent_le hn (show (η+A)+(-(A+h.delta+1)) ≤  -h.delta/2 by unfold η; linarith)
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) hH1)
  let q := if midSourceB (sc z) N ≤ midSourceT (sc z) N then b z N s else w z N s
  have hq0 : 0 ≤ q := by unfold q; split_ifs <;> first | exact hb0 _ _ _ | exact hw0 _ _ _
  have hq' : q ≤ (Cb+Cw)*(N:ℝ)^η*midChosenSource (sc z) N := by
    by_cases ht:midSourceB (sc z) N ≤ midSourceT (sc z) N
    · simp only [q,midChosenSource,if_pos ht]
      exact hB'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hNη.le) hBs)
    · simp only [q,midChosenSource,if_neg ht]
      exact hW'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hNη.le) hWs)
  have hlam : midCutoffLam h.delta N=(N:ℝ)^(-η) := by unfold midCutoffLam η; rw [max_eq_left hN]; congr 1; ring
  have hlaminv : (midCutoffLam h.delta N)⁻¹=(N:ℝ)^η := by
    rw [hlam,Real.rpow_neg hn0.le,inv_inv]
  have hLq := (hq z hzK).2.2.2
  have hU := (hq z hzK).2.1
  have hZerr : q*(2*z₂ z N s/midCutoffLam h.delta N) ≤
      2*(Cb+Cw)*Cz*Cq^2*(N:ℝ)^(-h.delta/2)*(sc z).H N := by
    rw [div_eq_mul_inv,hlaminv]
    have H := mul_le_mul hq' (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ' (by norm_num : (0:ℝ) ≤ 2)) hNη.le)
      (mul_nonneg (mul_nonneg (by norm_num) (hz0 z N s)) hNη.le)
      (mul_nonneg (mul_nonneg (add_nonneg hCb hCw) hNη.le) (hq z hzK).2.2.1)
    refine H.trans ?_
    have hUq : ((sc z).L N*midChosenSource (sc z) N)*midU (sc z) N ≤
        (Cq*(N:ℝ)^(-h.delta))*(Cq*(N:ℝ)^(-h.delta)*(sc z).H N) :=
      mul_le_mul hLq hU hU0 (by positivity)
    calc _ = 2*(Cb+Cw)*Cz*((N:ℝ)^η)^3*(((sc z).L N*midChosenSource (sc z) N)*midU (sc z) N) := by ring
      _  ≤  _ := by
        refine (mul_le_mul_of_nonneg_left hUq (by positivity)).trans ?_
        have heq : 2*(Cb+Cw)*Cz*((N:ℝ)^η)^3*
          (Cq*(N:ℝ)^(-h.delta)*(Cq*(N:ℝ)^(-h.delta)*(sc z).H N))=
          2*(Cb+Cw)*Cz*Cq^2*(N:ℝ)^(3*η-2*h.delta)*(sc z).H N := by
          rw [←Real.rpow_natCast ((N:ℝ)^η),←Real.rpow_mul hn0.le]
          have he : (N:ℝ)^(η*3)*(N:ℝ)^(-h.delta)*(N:ℝ)^(-h.delta)=(N:ℝ)^(3*η-2*h.delta) := by
            rw [←Real.rpow_add hn0,←Real.rpow_add hn0]
            congr 1; norm_num; ring
          rw [←he]; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hn (by unfold η; linarith)) (by positivity)) (by linarith)
  exact (add_le_add hPerr hZerr).trans_eq (by unfold C; ring)

end RieszChaos.ProofsB
