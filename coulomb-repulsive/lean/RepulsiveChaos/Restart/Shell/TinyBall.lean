module
public import RepulsiveChaos.Restart.Shell.Defs
public import RepulsiveChaos.Restart.Shell.Arith
public import RepulsiveChaos.Likelihood.ShellProof
public import RepulsiveChaos.Likelihood.Average

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- (TB1) Pointwise bound of the primitive for ANY odd kernel supported in the ball `4r` and bounded by `κ` (`shell_Q_sup` with `Cball = 4`,
`CK = κ r²`, `w u = 1 - u/τ`, the visit bound of `characteristic_visit`; the row term `3 shellD τ = O(κ r³ τ) ≤ O(κ r)` since `r² τ ≤ 1`).
No `+1` slack: do NOT use `primitive_shell_bounds` (its constant contains `+ 1`, which gives `q/r` instead of `q κ r`). -/
theorem tiny_ball_pair_sup (T pad Cdata cdata : ℝ) :
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ t τ r : ℝ, averagingWindow T pad τ t → τ ≤ τ₀ → 0 < r → r ≤ τ →
      ∀ κ : ℝ, 0 ≤ κ → ∀ K : Pos → Pos, (∀ x, K (-x) = -K x) → (∀ x : Pos, 4*r < ‖x‖ → K x = 0) →
      (∀ x, ‖K x‖ ≤ κ) → ∀ N : ℕ, 1 ≤ N → ∀ z z' : Phase,
        |primitiveP f φ K N τ t z z'| ≤ C*charge N*κ*r := by
  classical
  obtain ⟨Cvis, τ₀', hCvis, hτ₀', H⟩ := characteristic_visit T pad Cdata cdata 4 (by norm_num)
  set V := volume.real (Metric.ball (0:Pos) 1) with hV_def
  set I := ∫ y : Pos, Real.exp (-cdata * ‖y‖) with hI_def
  have hV : 0 ≤ V := measureReal_nonneg
  have hI : 0 ≤ I := integral_nonneg (fun y => (Real.exp_pos _).le)
  refine ⟨10 * (|Cdata|) * Cvis + 1920*Cdata^2*(V*I) + 1, min τ₀' 1, ?_, lt_min hτ₀' one_pos, ?_⟩
  · have h1 : 0 ≤ 10 * (|Cdata|) * Cvis := by positivity
    have h2 : 0 ≤ 1920*Cdata^2*(V*I) := by positivity
    linarith
  intro f hf φ hφ t τ r ht hτ0 hr hrτ κ hκ K hKodd hKs hKb N hN z z'
  have hτpos : 0 < τ := ht.2.2
  have hτ1 : τ ≤ 1 := hτ0.trans (min_le_right _ _)
  have hr1 : r ≤ 1 := hrτ.trans hτ1
  have hCpos : 0 < Cdata := hf.C_pos
  have habs : |Cdata| = Cdata := abs_of_pos hCpos
  have hcov : Icc t (t+τ) ⊆ paddedWindow T pad := ht.2.1
  have htw : t ∈ paddedWindow T pad := hcov ⟨le_refl t, by linarith⟩
  have hKb' : ∀ x, ‖K x‖ ≤ κ*r^2/r^2 := by
    intro x
    rw [mul_div_assoc, div_self (pow_ne_zero 2 hr.ne'), mul_one]
    exact hKb x
  have hVis := H f hf φ hφ t τ r ht (hτ0.trans (min_le_left _ _)) hr hrτ z z'
  have hw : ∀ u ∈ Icc (0:ℝ) τ, |(fun u : ℝ => 1 - u/τ) u| ≤ 1 := by
    intro u hu
    simp only
    rw [abs_le]
    constructor
    · have : u/τ ≤ 1 := (div_le_one hτpos).2 hu.2
      linarith
    · have : 0 ≤ u/τ := div_nonneg hu.1 hτpos.le
      linarith
  have hsq := shell_Q_sup hf (by norm_num : (0:ℝ) ≤ 4) hr (mul_nonneg hκ (sq_nonneg r)) hKodd
    hKb' hKs hφ.1 hτpos htw hcov z z' hVis hw
  have hκr : (κ*r^2)/r^2 = κ := by field_simp
  have hshell : shellD Cdata cdata 4 (κ*r^2) r = 640*Cdata^2*(V*I)*κ*r^3 := by
    unfold shellD
    rw [hκr, ← hV_def, ← hI_def]
    ring
  have hr2 : r^2*τ ≤ 1 := by nlinarith
  have hr3 : r^3*τ ≤ r := by nlinarith
  have key : 2*Cdata*(1+4)*κ*(Cvis*r) + 3*(640*Cdata^2*(V*I)*κ*r^3)*τ ≤
      (10*Cdata*Cvis + 1920*Cdata^2*(V*I))*κ*r := by
    have := mul_le_mul_of_nonneg_left hr3 (by positivity : (0:ℝ) ≤ 1920*Cdata^2*(V*I)*κ)
    nlinarith [this]
  have hbnd : ‖∫ u in Icc 0 τ, (1 - u/τ) * centredScore f K (t+u) (φ (t+u) t z) (φ (t+u) t z')‖ ≤
      (10*Cdata*Cvis + 1920*Cdata^2*(V*I))*κ*r := by
    refine hsq.trans (le_of_eq_of_le ?_ key)
    rw [hκr, hshell]
  have hc0 : 0 ≤ charge N := by unfold charge; positivity
  have hcr : 0 ≤ charge N * κ * r := by positivity
  rw [primitiveP, abs_mul, abs_of_nonneg hc0, ← Real.norm_eq_abs, habs]
  calc charge N * ‖∫ u in Icc 0 τ, (1 - u/τ) * centredScore f K (t+u) (φ (t+u) t z) (φ (t+u) t z')‖
      ≤ charge N * ((10*Cdata*Cvis + 1920*Cdata^2*(V*I))*κ*r) :=
        mul_le_mul_of_nonneg_left hbnd hc0
    _ ≤ (10*Cdata*Cvis + 1920*Cdata^2*(V*I) + 1)*charge N*κ*r := by nlinarith [hcr]

/-- The averaging window and its size (TB3). -/
theorem avgTau_window (δ T pad τ₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hpad : 0 < pad) (hτ : 0 < τ₀) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → avgTau δ N ≤ τ₀ ∧ (N:ℝ)^(-5:ℝ) ≤ avgTau δ N ∧
      ∀ t ∈ Icc (0:ℝ) T, averagingWindow T pad (avgTau δ N) t := by
  have hlim : Filter.Tendsto (fun x : ℝ => x^(-(1/6-δ/6))) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hthr : 0 < min τ₀ (pad/2) := lt_min hτ (by linarith)
  have hev := (hlim.eventually (gt_mem_nhds hthr))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hx1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN1
  have hx0 : (0:ℝ) < (N:ℝ) := by linarith
  have hav : avgTau δ N = (N:ℝ)^(-(1/6-δ/6)) := by
    unfold avgTau; congr 1; ring
  have hsmall : avgTau δ N < min τ₀ (pad/2) := by
    have := hN₀ N hN0
    rw [hav]; exact this
  have hτ_le : avgTau δ N ≤ τ₀ := le_trans hsmall.le (min_le_left _ _)
  have hτ_pad : avgTau δ N < pad/2 := lt_of_lt_of_le hsmall (min_le_right _ _)
  have hτpos : 0 < avgTau δ N := by unfold avgTau; exact Real.rpow_pos_of_pos hx0 _
  refine ⟨hτ_le, ?_, fun t ht => ?_⟩
  · unfold avgTau
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  · refine ⟨ht, ?_, hτpos⟩
    intro x hx
    constructor
    · linarith [ht.1, hx.1]
    · linarith [hx.2, ht.2]

/-- (TB4) Assembly of `primitive_tiny_ball`: `r = N^{-5}`, `κ = Csh core^{-2}`, TB1 for each ordered pair, at most `N²/2` pairs of `S`,
TB2 with `γ = 1`, `C` the TB1 constant times `Csh`. -/
theorem primitive_tiny_ball_assembly (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCsh : 0 < Csh) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ t ∈ Icc 0 T, ∀ K₀ : Pos → Pos,
    Continuous K₀ → (∀ x, K₀ (-x) = -K₀ x) →
    (∀ x, 4*(N:ℝ)^(-5:ℝ) < ‖x‖ → K₀ x=0) →
    (∀ x, ‖K₀ x‖ ≤ Csh*(coreRadius δ N)^(-2:ℝ)) →
    ∀ Z : Config N, ∀ S : Finset (Fin N),
      (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j),
        |primitiveP f φ K₀ N (avgTau δ N) t (Z i) (Z j)|) ≤
          C*likelihoodScale δ N*spacingD N*(N:ℝ)^(-γ) := by
  by_cases hpad : 0 < pad
  swap
  · refine ⟨1, 1, one_pos, one_pos, 0, ?_⟩
    intro N _ _ f hf
    exact (hpad hf.pad_pos).elim
  obtain ⟨C₁, τ₀, hC₁, hτ₀, H⟩ := tiny_ball_pair_sup T pad Cdata cdata
  obtain ⟨N₁, hN₁⟩ := avgTau_window δ T pad τ₀ hδ hδ' hpad hτ₀
  obtain ⟨N₂, hN₂⟩ := tiny_ball_arith δ hδ hδ'
  refine ⟨C₁*Csh, 1, mul_pos hC₁ hCsh, one_pos, max N₁ (max N₂ 2), ?_⟩
  intro N hN hN2 f hf φ hφ t ht K₀ hK₀c hK₀o hK₀s hK₀b Z S
  have hNa := hN₁ N (le_trans (le_max_left _ _) hN)
  have hNb := hN₂ N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  have hx2 : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN2
  have hx0 : (0:ℝ) < (N:ℝ) := by linarith
  have hcore : 0 < coreRadius δ N := by
    unfold coreRadius; exact Real.rpow_pos_of_pos hx0 _
  have hκ : 0 ≤ Csh*(coreRadius δ N)^(-2:ℝ) :=
    mul_nonneg hCsh.le (Real.rpow_nonneg hcore.le _)
  have hr0 : 0 < (N:ℝ)^(-5:ℝ) := Real.rpow_pos_of_pos hx0 _
  have hB0 : 0 ≤ C₁*charge N*(Csh*(coreRadius δ N)^(-2:ℝ))*(N:ℝ)^(-5:ℝ) := by
    have : 0 ≤ charge N := by unfold charge; positivity
    positivity
  have hB : ∀ z z' : Phase, |primitiveP f φ K₀ N (avgTau δ N) t z z'| ≤
      C₁*charge N*(Csh*(coreRadius δ N)^(-2:ℝ))*(N:ℝ)^(-5:ℝ) := fun z z' =>
    H f hf φ hφ t (avgTau δ N) ((N:ℝ)^(-5:ℝ)) (hNa.2.2 t ht) hNa.1 hr0 hNa.2.1 _ hκ K₀ hK₀o
      (fun x hx => hK₀s x hx) hK₀b N (by omega) z z'
  have hsum : (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j),
      |primitiveP f φ K₀ N (avgTau δ N) t (Z i) (Z j)|) ≤
      ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j),
        C₁*charge N*(Csh*(coreRadius δ N)^(-2:ℝ))*(N:ℝ)^(-5:ℝ) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hB (Z i) (Z j)
  have hcount : ∀ i : Fin N, ((S.filter (fun j => i < j)).card : ℝ) ≤ N := by
    intro i
    have h1 := (Finset.card_filter_le S (fun j => i < j)).trans (Finset.card_le_univ S)
    rw [Fintype.card_fin] at h1
    exact_mod_cast h1
  have hinner : ∀ i ∈ S, ∑ j ∈ S.filter (fun j => i < j),
      C₁*charge N*(Csh*(coreRadius δ N)^(-2:ℝ))*(N:ℝ)^(-5:ℝ) ≤
        (N:ℝ)*(C₁*charge N*(Csh*(coreRadius δ N)^(-2:ℝ))*(N:ℝ)^(-5:ℝ)) := by
    intro i _
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcount i) hB0
  have hSc : (S.card : ℝ) ≤ N := by
    have h1 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
    exact_mod_cast h1
  have houter : ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j),
      C₁*charge N*(Csh*(coreRadius δ N)^(-2:ℝ))*(N:ℝ)^(-5:ℝ) ≤
        (N:ℝ)*((N:ℝ)*(C₁*charge N*(Csh*(coreRadius δ N)^(-2:ℝ))*(N:ℝ)^(-5:ℝ))) := by
    refine (Finset.sum_le_sum hinner).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hSc (mul_nonneg (by positivity) hB0)
  have hT := mul_le_mul_of_nonneg_left hNb (mul_nonneg hC₁.le hCsh.le)
  have hfin : (N:ℝ)*((N:ℝ)*(C₁*charge N*(Csh*(coreRadius δ N)^(-2:ℝ))*(N:ℝ)^(-5:ℝ))) ≤
      C₁*Csh*(likelihoodScale δ N*spacingD N*(N:ℝ)^(-1:ℝ)) := by
    refine le_trans (le_of_eq ?_) hT
    ring
  have hfin2 : C₁*Csh*likelihoodScale δ N*spacingD N*(N:ℝ)^(-(1:ℝ)) =
      C₁*Csh*(likelihoodScale δ N*spacingD N*(N:ℝ)^(-1:ℝ)) := by ring
  rw [hfin2]
  exact hsum.trans (houter.trans hfin)

end RepulsiveChaos
