module

public import RieszChaos.ProofsB.Mid.MidUniformExponent

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Filter Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- All residual quantities from the manuscript, including the
small terms outside the tables and the missing mean C₁M₁. -/
noncomputable def midRawResidualScale (sc : MidScales) (N : ℕ) : ℝ :=
  sc.h N^(-(1:ℝ)/2)*sc.r N^sc.d+sc.r N^sc.d+Real.sqrt (sc.h N)*sc.r N^sc.d+
  mid1First sc N+mid1Second sc N+mid2First sc N+mid2Second sc N+mid3 sc N+
  midD sc N*sc.B N^sc.d+sc.r N^sc.d*sc.L N^2*sc.B N^sc.d+midC1 sc N*midM1 sc N

/-- Uniform residual power bookkeeping directly from the frozen scale
hypotheses. No extra assumption on r or d, and no fixed N loss. -/
theorem mid_uniform_raw_residual {K : Set ℝ} {sc : ℝ → MidScales}
    (h : ShellMidScaleData K sc) :
    ∃ C : ℝ,0  ≤  C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,
      midRawResidualScale (sc z) N  ≤
      C*((sc z).h N^(-(1:ℝ)/2)*(sc z).r N^(sc z).d+(N:ℝ)^(-h.delta)*(sc z).H N) := by
  obtain ⟨Ch,hCh,Hh⟩ := h.h_little
  obtain ⟨CL,hCL,HL⟩ := h.L_little_h
  obtain ⟨CB,hCB,HB⟩ := h.B_little_L
  obtain ⟨C11,hC11,H11⟩ := h.mid1_first
  obtain ⟨C12,hC12,H12⟩ := h.mid1_second
  obtain ⟨C21,hC21,H21⟩ := h.mid2_first
  obtain ⟨C22,hC22,H22⟩ := h.mid2_second
  obtain ⟨C3,hC3,H3⟩ := h.mid3_little
  have Hlim : Tendsto (fun N : ℕ=>(N:ℝ)^(-h.delta)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop h.delta_pos).comp tendsto_natCast_atTop_atTop
  have Hlim' : ∀ᶠ N : ℕ in atTop,
      Ch*(N:ℝ)^(-h.delta)  ≤  1 ∧ CL*(N:ℝ)^(-h.delta)  ≤  1 ∧ CB*(N:ℝ)^(-h.delta)  ≤  1 := by
    have H (A : ℝ) : ∀ᶠ N : ℕ in atTop,A*(N:ℝ)^(-h.delta)  ≤  1 := by
      have H' : Tendsto (fun N : ℕ=>A*(N:ℝ)^(-h.delta)) atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul Hlim
      exact (H'.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ H=>H.le)
    filter_upwards [H Ch,H CL,H CB] with N ha hb hc
    exact ⟨ha,hb,hc⟩
  let C := 3+C11+C12+C21+C22+2*C3+Ch^2+(CL*Ch)^2
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [Hh,HL,HB,H11,H12,H21,H22,H3,Hlim',h.positive_lengths,h.r_le_h,h.H_ge_one,
    eventually_ge_atTop (1:ℕ)] with N hh hL hB h11 h12 h21 h22 h3 hlim hp hrh hH hN z hz
  obtain ⟨hr,hhs,hc,hBs,hLs,he,hν⟩ := hp z hz
  let a := (N:ℝ)^(-h.delta)
  let H := (sc z).H N
  let r := (sc z).r N
  let h' := (sc z).h N
  let L := (sc z).L N
  let B := (sc z).B N
  let d := (sc z).d
  have ha0 : 0 ≤ a := by unfold a; positivity
  have ha1 : a  ≤  1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by linarith [h.delta_pos])
  have hH1 : 1  ≤  H := hH z hz
  have hh1 : h'  ≤  1 := (hh z hz).trans (by simpa [a] using hlim.1)
  have hr1 : r  ≤  1 := (hrh z hz).trans hh1
  have hL1 : L  ≤  1 := (hL z hz).trans (mul_le_one₀ hlim.2.1 hhs.le hh1)
  have hB1 : B  ≤  1 := (hB z hz).trans (mul_le_one₀ hlim.2.2 hLs.le hL1)
  have hd : 0 ≤ d := h.d_nonneg z hz
  have hrd : r^d  ≤  1 := Real.rpow_le_one hr.le hr1 hd
  have hBd : B^d  ≤  1 := Real.rpow_le_one hBs.le hB1 hd
  have hpowA : 0 ≤ h' ^ (-(1:ℝ)/2)*r^d := by unfold h' r d; positivity
  have hb1 : r^d ≤ h' ^ (-(1:ℝ)/2)*r^d := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hhs hh1 (by norm_num : -(1:ℝ)/2≤0))
      (show 0≤r^d by positivity)
  have hb2 : Real.sqrt h'*r^d  ≤  h' ^ (-(1:ℝ)/2)*r^d := by
    refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hh1) (by positivity)).trans ?_
    rw [one_mul]; exact hb1
  have hsmall1 : midD (sc z) N*B^d  ≤  Ch^2*a*H := by
    have Hh' : h'  ≤  Ch*a := by simpa [h',a] using hh z hz
    have Hsq := pow_le_pow_left₀ hhs.le Hh' 2
    change h'^2*r^d*B^d  ≤  _
    have hR : h'^2*r^d*B^d  ≤  h'^2 := by
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrd (sq_nonneg _)) (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hBd (by positivity)).trans_eq (by ring))
    refine hR.trans (Hsq.trans ?_)
    have ha2 : a^2  ≤  a*H := by nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1),mul_nonneg ha0 (sub_nonneg.mpr hH1)]
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left ha2 (sq_nonneg _)).trans_eq (by ring)
  have hsmall2 : r^d*L^2*B^d  ≤  (CL*Ch)^2*a*H := by
    have HL' : L  ≤  CL*Ch*a := by
      have hhC : h' ≤ Ch := (hh z hz).trans (by
        simp only [mul_one]
        exact (mul_le_mul_of_nonneg_left ha1 hCh).trans_eq (mul_one _))
      exact (hL z hz).trans ((mul_le_mul_of_nonneg_left hhC (by positivity : 0≤CL*a)).trans_eq (by ring))
    have Hsq := pow_le_pow_left₀ hLs.le HL' 2
    have hR : r^d*L^2*B^d  ≤  L^2 := by
      have h1 := mul_le_mul_of_nonneg_right hrd (sq_nonneg L)
      rw [one_mul] at h1
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hBd (sq_nonneg L)).trans_eq (by ring))
    refine hR.trans (Hsq.trans ?_)
    have ha2 : a^2  ≤  a*H := by nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1),mul_nonneg ha0 (sub_nonneg.mpr hH1)]
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left ha2 (sq_nonneg _)).trans_eq (by ring)
  have hmean : midC1 (sc z) N*midM1 (sc z) N  ≤  mid3 (sc z) N := by
    have heq : midC1 (sc z) N*midM1 (sc z) N=
      midC1 (sc z) N*(h'*r^(-1+d))*h'^2 := by
      unfold h' r d midM1 midD
      rw [Real.rpow_add hr,Real.rpow_neg_one]
      ring
    rw [heq]
    have hbase : midC1 (sc z) N*(h'*r^(-1+d))*h'^2  ≤  midC1 (sc z) N*(h'*r^(-1+d)) := by
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hhs.le hh1) (by unfold midC1 h' r d; positivity)).trans_eq (by ring)
    refine hbase.trans ?_
    unfold mid3
    have h1 : 0 ≤ (N:ℝ)^(-(3:ℝ)/2)*midM2 (sc z) N*midC2 (sc z) N*(sc z).B N^(-2+(sc z).d) := by
      simp only [midM2,midG,midC2]; positivity
    have h2 : 0 ≤ (N:ℝ)^((2-(sc z).d)/3)*midD (sc z) N*(sc z).L N^2*(sc z).B N^(sc z).d := by unfold midD; positivity
    have h3 : 0 ≤ midD (sc z) N*((sc z).nu N)⁻¹*(sc z).B N^(2*(sc z).d) := by unfold midD; positivity
    unfold h' r d
    nlinarith [h1,h2,h3]
  have hbase : midRawResidualScale (sc z) N  ≤
      3*(h'^(-(1:ℝ)/2)*r^d)+(C11+C12+C21+C22+2*C3+Ch^2+(CL*Ch)^2)*a*H := by
    unfold midRawResidualScale
    change _  ≤  _
    nlinarith [h11 z hz,h12 z hz,h21 z hz,h22 z hz,h3 z hz,hb1,hb2,hsmall1,hsmall2,hmean]
  refine hbase.trans ?_
  change 3*(h'^(-(1:ℝ)/2)*r^d)+(C11+C12+C21+C22+2*C3+Ch^2+(CL*Ch)^2)*a*H ≤ C*(h'^(-(1:ℝ)/2)*r^d+a*H)
  have HC : 0 ≤ C11+C12+C21+C22+2*C3+Ch^2+(CL*Ch)^2 := by positivity
  unfold C
  have haH : 0 ≤ a*H := mul_nonneg ha0 (by linarith)
  nlinarith only [mul_nonneg HC hpowA,mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) haH]

end RieszChaos.ProofsB
