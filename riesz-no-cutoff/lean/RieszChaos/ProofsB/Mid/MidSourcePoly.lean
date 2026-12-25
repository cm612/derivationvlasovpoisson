module

public import RieszChaos.ProofsB.Mid.MidChosenObservable
public import RieszChaos.ProofsB.Mid.MidResidualBudget

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Filter Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- Entire second norm scale of retained T. -/
noncomputable def midTNormScale (sc : MidScales) (N : ℕ) : ℝ :=
  midSourceT sc N+Real.sqrt (sc.h N)*sc.r N^sc.d

/-- The source scales are bounded by one polynomial uniformly in
the compact shell family. Thus the arbitrarily-small P-tail may
absorb them, without a maximum over labels or any fixed loss on Z. -/
theorem mid_uniform_source_poly {K : Set ℝ} {sc : ℝ → MidScales}
    (h : ShellMidScaleData K sc) :
    ∃ A : ℝ,0  ≤  A ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,
      0  ≤  midSourceB (sc z) N ∧ 0  ≤  midTNormScale (sc z) N ∧
      midSourceB (sc z) N  ≤  (N:ℝ)^A ∧ midTNormScale (sc z) N  ≤  2*(N:ℝ)^A := by
  obtain ⟨C,HC⟩ := h.uniform_power_lower
  let D := max C 1
  have hD : 0<D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨Ch,hCh,Hh⟩ := h.h_little
  have Hlim : Tendsto (fun N : ℕ=>Ch*(N:ℝ)^(-h.delta)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop h.delta_pos).comp tendsto_natCast_atTop_atTop))
  have He : ∀ᶠ N : ℕ in atTop,Ch*(N:ℝ)^(-h.delta)  ≤  1 :=
    (Hlim.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ h=>h.le)
  refine ⟨2*D,by positivity,?_⟩
  filter_upwards [HC,Hh,He,h.r_le_h,h.positive_lengths,eventually_ge_atTop (1:ℕ)] with N hC hh he hrh hp hN z hz
  obtain ⟨hr,hhs,hc,hB,hL,hE,hν⟩ := hp z hz
  have hn : (1:ℝ)  ≤  N := by exact_mod_cast hN
  have hn0 : 0<(N:ℝ) := by linarith
  have hd := h.d_nonneg z hz
  have hdhalf := h.d_lt_half z hz
  have hh1 : (sc z).h N  ≤  1 := (hh z hz).trans (by simpa using he)
  have hr1 : (sc z).r N  ≤  1 := (hrh z hz).trans hh1
  have hlow : (N:ℝ)^(-D)  ≤  (N:ℝ)^(-C) := Real.rpow_le_rpow_of_exponent_le hn (by unfold D; linarith [le_max_left C (1:ℝ)])
  have hrlow := hlow.trans (hC z hz).1
  have hclow := hlow.trans (hC z hz).2.2.1
  have hpow (x q : ℝ) (hx : (N:ℝ)^(-D)  ≤  x) (hq : q  ≤  0) (hqlow : -1 ≤ q) :
      x^q  ≤  (N:ℝ)^D := by
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn0 _) hx hq).trans ?_
    rw [←Real.rpow_mul hn0.le]
    exact Real.rpow_le_rpow_of_exponent_le hn (by nlinarith [mul_nonneg hD.le (show 0 ≤ q+1 by linarith)])
  have hB : midSourceB (sc z) N  ≤  (N:ℝ)^D :=
    hpow _ _ hrlow (by linarith) (by linarith)
  have hrp : (sc z).r N^(-1+(sc z).d)  ≤  (N:ℝ)^D :=
    hpow _ _ hrlow (by linarith) (by linarith)
  have hcp : (sc z).c N^(-(1:ℝ)/2+(sc z).d)  ≤  (N:ℝ)^D :=
    hpow _ _ hclow (by linarith) (by linarith)
  have hG : midG (sc z) N  ≤  (N:ℝ)^D := by
    unfold midG
    have H := Real.rpow_le_one hhs.le hh1 (by norm_num : 0 ≤ (3:ℝ)/2)
    exact (mul_le_mul H hrp (by positivity) (by positivity)).trans_eq (one_mul _)
  have hT : midSourceT (sc z) N  ≤  (N:ℝ)^(2*D) := by
    unfold midSourceT
    have H := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num : -(1:ℝ)/2 ≤ 0)
    refine (mul_le_mul (mul_le_mul H hG (by unfold midG; positivity) zero_le_one) hcp (by positivity) (by positivity)).trans_eq ?_
    rw [one_mul,←Real.rpow_add hn0]
    congr 1; ring
  have hTextra : Real.sqrt ((sc z).h N)*(sc z).r N^(sc z).d  ≤  (N:ℝ)^(2*D) := by
    refine (mul_le_mul (Real.sqrt_le_one.mpr hh1) (Real.rpow_le_one hr.le hr1 hd)
      (by positivity) zero_le_one).trans ?_
    simpa using (Real.one_le_rpow hn (by positivity : 0 ≤ 2*D))
  exact ⟨by unfold midSourceB; positivity,by unfold midTNormScale midSourceT midG; positivity,
    hB.trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith)),
    (add_le_add hT hTextra).trans_eq (by ring)⟩

end RieszChaos.ProofsB
