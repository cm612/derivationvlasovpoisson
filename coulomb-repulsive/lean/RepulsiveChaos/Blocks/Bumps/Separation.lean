module
public import RepulsiveChaos.Blocks.Bumps.SumPath
public import RepulsiveChaos.Blocks.Bumps.FamilyCount
public import RepulsiveChaos.Blocks.Bumps.SumActive
public import RepulsiveChaos.Infra.Scales

/-! # Part BE, separation and plateau (BE3): scale and drift helpers. -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- `H = q W` with `q = N^{-(1/12-δ/100)}`. -/
theorem blockH_eq_q_mul_bumpW (δ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    blockH N = (N:ℝ)^(-(1/12 - δ/100)) * bumpW δ N := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  unfold blockH spacingD bumpW
  rw [← Real.rpow_add hN0, Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]
  congr 1
  ring

/-- `D = H²`. -/
theorem spacingD_eq_blockH_sq (N : ℕ) : spacingD N = blockH N ^ 2 := by
  unfold blockH
  rw [Real.sq_sqrt]
  unfold spacingD
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- Eventual smallness of the scale ratios `q = H/W` and `L q`. -/
theorem scale_small (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N ∧
      (N:ℝ)^(-(1/12 - δ/100)) ≤ ε ∧ logScale N * (N:ℝ)^(-(1/12 - δ/100)) ≤ ε := by
  have ha : 0 < (1/12 - δ/100 : ℝ) := by linarith
  have hβ : 0 < (1/12 - δ/100)/2 := by linarith
  obtain ⟨C, hC, hlog⟩ := log_power_small 1 ((1/12 - δ/100)/2) hβ
  set ε' := ε / (C + 1) with hε'
  have hε'pos : 0 < ε' := div_pos hε (by linarith)
  have ht : Tendsto (fun N : ℕ => (N:ℝ)^(-((1/12 - δ/100)/2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hβ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 ht).2 ε' hε'pos)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hNpos : (0:ℝ) < N := by linarith
  have hlt : (N:ℝ)^(-((1/12 - δ/100)/2)) < ε' := hN₀ N hNN₀
  have hCε : C * ε' ≤ ε := by
    rw [hε', ← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  have hε'le : ε' ≤ ε := by
    rw [hε']
    exact div_le_self hε.le (by linarith)
  have hq : (N:ℝ)^(-(1/12 - δ/100)) ≤ (N:ℝ)^(-((1/12 - δ/100)/2)) :=
    Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
  refine ⟨hN1, by linarith, ?_⟩
  have hL : logScale N ≤ C * (N:ℝ)^((1/12 - δ/100)/2) := by
    have := hlog N hN1
    simpa using this
  have hprod : (N:ℝ)^((1/12 - δ/100)/2) * (N:ℝ)^(-(1/12 - δ/100)) =
      (N:ℝ)^(-((1/12 - δ/100)/2)) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  have hqnn : 0 ≤ (N:ℝ)^(-(1/12 - δ/100)) := Real.rpow_nonneg hNpos.le _
  calc logScale N * (N:ℝ)^(-(1/12 - δ/100))
      ≤ (C * (N:ℝ)^((1/12 - δ/100)/2)) * (N:ℝ)^(-(1/12 - δ/100)) :=
        mul_le_mul_of_nonneg_right hL hqnn
    _ = C * (N:ℝ)^(-((1/12 - δ/100)/2)) := by rw [mul_assoc, hprod]
    _ ≤ C * ε' := mul_le_mul_of_nonneg_left hlt.le hC.le
    _ ≤ ε := hCε

/-- Drift of a path: `‖x u − x 0 − u v 0‖ ≤ C u` if `‖v s − v 0‖ ≤ C` on `[0,u)`. -/
theorem drift_bound (x v : ℝ → Pos) (hx : ∀ s, HasDerivAt x (v s) s) (u : ℝ) (hu : 0 ≤ u) (C : ℝ)
    (hC : ∀ s ∈ Ico 0 u, ‖v s - v 0‖ ≤ C) :
    ‖x u - x 0 - u • v 0‖ ≤ C * u := by
  have hf : ∀ s, HasDerivAt (fun s => x s - s • v 0) (v s - v 0) s := by
    intro s
    have h1 : HasDerivAt (fun s => x s - s • v 0) (v s - (1:ℝ) • v 0) s :=
      (hx s).sub ((hasDerivAt_id' s).smul_const (v 0))
    rw [one_smul] at h1
    exact h1
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => x s - s • v 0)
    (f' := fun s => v s - v 0) (fun s _ => (hf s).hasDerivWithinAt) (fun s hs => hC s hs) u
    ⟨hu, le_rfl⟩
  simp only [zero_smul, sub_zero] at h
  have e : x u - u • v 0 - x 0 = x u - x 0 - u • v 0 := by abel
  rw [e] at h
  simpa using h

/-- Endpoint version: a bound on `[0,τ)` extends to `τ` by continuity. -/
theorem endpoint_drift (v : ℝ → Pos) (hv : Continuous v) (τ : ℝ) (hτ : 0 ≤ τ) (C : ℝ) (hC0 : 0 ≤ C)
    (h : ∀ s ∈ Ico 0 τ, ‖v s - v 0‖ ≤ C) : ‖v τ - v 0‖ ≤ C := by
  rcases hτ.eq_or_lt with h0 | hpos
  · subst h0
    simpa using hC0
  · have hcl : closure (Ico 0 τ) ⊆ {s | ‖v s - v 0‖ ≤ C} :=
      closure_minimal h (isClosed_le (hv.sub continuous_const).norm continuous_const)
    have hmem : τ ∈ closure (Ico 0 τ) := by
      rw [closure_Ico hpos.ne]
      exact ⟨hτ, le_rfl⟩
    exact hcl hmem

/-- The position of a label is differentiable with derivative its velocity. -/
theorem blockPath_fst_deriv (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ) (l : Fin N) (u : ℝ) :
    HasDerivAt (fun s => (blockPath b s l).1) (blockPath b u l).2 u :=
  ((hasDerivAt_pi.1 ((blockPath_regular b hg).2.2 u) l)).fst

theorem blockPath_snd_cont (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ) (l : Fin N) :
    Continuous (fun s => (blockPath b s l).2) :=
  continuous_snd.comp ((continuous_apply l).comp (blockPath_regular b hg).1)

/-- Stress coordinate of the velocity bump, in the velocity variable `v`. -/
noncomputable def aV (b : PhysicalBlock N) (j : Fin N) (u : ℝ) (z1 v : Pos) : Pos :=
  ((blockH N * bumpW b.δ N)⁻¹) • (z1 - u • v - (blockInitial b j).1)

/-- Velocity coordinate of the velocity bump. -/
noncomputable def bV (b : PhysicalBlock N) (j : Fin N) (v : Pos) : Pos :=
  (bumpW b.δ N)⁻¹ • (v - (blockInitial b j).2)

/-- (BE3a, core) A label of another launch group is outside the bump of `j` at time `u ≤ H`. -/
theorem sepA_core (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N)
    (hg : b.initial ∈ goodInitial b.δ b.σ) (hN1 : 1 ≤ N)
    (hsmall : b.C₀ * blockH N ≤ bumpW b.δ N)
    (j l : Fin N) (u : ℝ) (hu : 0 ≤ u) (huH : u ≤ blockH N)
    (hguard : ∀ s ∈ Icc 0 u, ‖(blockPath b s l).2 - (blockInitial b l).2‖ ≤ b.C₀ * blockH N)
    (hnot : ¬ sameLaunchGroup b.δ (blockInitial b) l j) :
    ψ (aV b j u (blockPath b u l).1 (blockPath b u l).2) * ψ (bV b j (blockPath b u l).2) = 0 := by
  obtain ⟨hW, hH⟩ := bump_scales_pos b hN1
  have hHW : 0 < blockH N * bumpW b.δ N := mul_pos hH hW
  have hdl : ‖(blockPath b u l).1 - (blockInitial b l).1 - u • (blockInitial b l).2‖ ≤
      (b.C₀ * blockH N) * u :=
    drift_bound (fun s => (blockPath b s l).1) (fun s => (blockPath b s l).2)
      (fun s => blockPath_fst_deriv b hg l s) u hu (b.C₀ * blockH N)
      (fun s hs => hguard s ⟨hs.1, hs.2.le⟩)
  have hguard_u := hguard u ⟨hu, le_rfl⟩
  have hvu : ‖u • ((blockPath b u l).2 - (blockInitial b l).2)‖ ≤ blockH N * (b.C₀ * blockH N) := by
    rw [norm_smul, Real.norm_of_nonneg hu]
    exact mul_le_mul huH hguard_u (norm_nonneg _) hH.le
  have hAu : (b.C₀ * blockH N) * u ≤ bumpW b.δ N * blockH N :=
    mul_le_mul hsmall huH hu hW.le
  have hnot' : ¬ (pairDist (blockInitial b) l j ≤ 100 * blockH N * bumpW b.δ N ∧
      pairSpeed (blockInitial b) l j ≤ 100 * bumpW b.δ N) :=
    fun h => hnot (Relation.ReflTransGen.single h)
  rcases not_and_or.1 hnot' with h1 | h1
  · refine mul_eq_zero_of_left ?_ _
    simp only [pairDist, not_le] at h1
    have hkey : (blockInitial b l).1 - (blockInitial b j).1 =
        ((blockPath b u l).1 - u • (blockPath b u l).2 - (blockInitial b j).1 -
          ((blockPath b u l).1 - (blockInitial b l).1 - u • (blockInitial b l).2)) +
          u • ((blockPath b u l).2 - (blockInitial b l).2) := by
      simp only [smul_sub]
      abel
    have htri : ‖(blockInitial b l).1 - (blockInitial b j).1‖ ≤
        ‖(blockPath b u l).1 - u • (blockPath b u l).2 - (blockInitial b j).1‖ +
          ‖(blockPath b u l).1 - (blockInitial b l).1 - u • (blockInitial b l).2‖ +
          ‖u • ((blockPath b u l).2 - (blockInitial b l).2)‖ := by
      rw [hkey]
      refine (norm_add_le _ _).trans ?_
      have := norm_sub_le ((blockPath b u l).1 - u • (blockPath b u l).2 - (blockInitial b j).1)
        ((blockPath b u l).1 - (blockInitial b l).1 - u • (blockInitial b l).2)
      linarith
    have hz : 10 * (blockH N * bumpW b.δ N) ≤
        ‖(blockPath b u l).1 - u • (blockPath b u l).2 - (blockInitial b j).1‖ := by
      nlinarith [hdl, hvu, hAu, htri, h1]
    have h10 : 10 ≤ ‖aV b j u (blockPath b u l).1 (blockPath b u l).2‖ := by
      unfold aV
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hHW.le)]
      rw [← div_eq_inv_mul, le_div_iff₀ hHW]
      linarith
    exact hψ.2.2.2 _ h10
  · refine mul_eq_zero_of_right _ ?_
    simp only [pairSpeed, not_le] at h1
    have htri : ‖(blockInitial b l).2 - (blockInitial b j).2‖ ≤
        ‖(blockPath b u l).2 - (blockInitial b j).2‖ + ‖(blockPath b u l).2 - (blockInitial b l).2‖ := by
      have := norm_sub_le ((blockPath b u l).2 - (blockInitial b j).2)
        ((blockPath b u l).2 - (blockInitial b l).2)
      have e : (blockInitial b l).2 - (blockInitial b j).2 =
          ((blockPath b u l).2 - (blockInitial b j).2) - ((blockPath b u l).2 - (blockInitial b l).2) := by
        abel
      rw [e]
      exact this
    have hguard' : ‖(blockPath b u l).2 - (blockInitial b l).2‖ ≤ bumpW b.δ N := le_trans hguard_u hsmall
    have hz : 10 * bumpW b.δ N ≤ ‖(blockPath b u l).2 - (blockInitial b j).2‖ := by
      linarith
    have h10 : 10 ≤ ‖bV b j (blockPath b u l).2‖ := by
      unfold bV
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hW.le)]
      rw [← div_eq_inv_mul, le_div_iff₀ hW]
      linarith
    exact hψ.2.2.2 _ h10

theorem C0_mul_le_one (C q : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ 1/(|C|+2)) : |C| * q ≤ 1 := by
  have hk : (0:ℝ) < |C| + 2 := by positivity
  have h := (le_div_iff₀ hk).1 hq
  nlinarith [abs_nonneg C]

/-- (BE3a, entry form) The bump of an entry `e'` vanishes at a label of another launch group. -/
theorem sepA_entry (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N)
    (hg : b.initial ∈ goodInitial b.δ b.σ) (hN1 : 1 ≤ N)
    (hsmall : b.C₀ * blockH N ≤ bumpW b.δ N)
    (e' : GroupEntry N) (u : ℝ) (hu : 0 ≤ u) (huH : u ≤ blockH N) (l : Fin N)
    (hguard : ∀ s ∈ Icc 0 u, ‖(blockPath b s l).2 - (blockInitial b l).2‖ ≤ b.C₀ * blockH N)
    (hnot : ¬ sameLaunchGroup b.δ (blockInitial b) l (causeLabel e'.cause)) :
    encounterBump ψ b [e'] u (blockPath b u l) = 0 := by
  rcases e' with ⟨t, lab, c⟩
  cases c with
  | velocity j' => simp [encounterBump]
  | encounter i' j =>
    simp only [encounterBump, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    split_ifs with hlt
    · have h := sepA_core ψ hψ b hg hN1 hsmall j l u hu huH hguard hnot
      simp only [aV, bV] at h
      rw [h, mul_zero]
    · simp

/-- (BE3b) Plateau at an encounter entry: both factors equal `1` at its trigger time. -/
theorem sepB_entry (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N)
    (hg : b.initial ∈ goodInitial b.δ b.σ) (hN1 : 1 ≤ N)
    (hsmallW : |b.C₀| * blockH N ≤ bumpW b.δ N)
    (hgR : groupRadius N ≤ blockH N * bumpW b.δ N)
    (es : List (GroupEntry N)) (hes : EntryTraceValid b es) (hlen : b.len ≤ blockH N)
    (l : ℕ) (hl : l < es.length) (i j : Fin N) (hcause : (es[l]).cause = EntryCause.encounter i j) :
    ψ (aV b j (es[l]).time (blockPath b (es[l]).time i).1 (blockPath b (es[l]).time i).2) = 1 ∧
      ψ (bV b j (blockPath b (es[l]).time i).2) = 1 := by
  have hC := hes.1 l hl
  obtain ⟨hτmem, hdisj, hlab, htrig, hord, -⟩ := hC
  rw [hcause] at htrig hlab
  simp only [entryTriggered, causeLabel] at htrig hlab
  obtain ⟨hi_b, hj_b, hdist, hspeed⟩ := htrig
  obtain ⟨hW, hH⟩ := bump_scales_pos b hN1
  have hHW : 0 < blockH N * bumpW b.δ N := mul_pos hH hW
  set τ := (es[l]).time with hτdef
  have hτ0 : 0 ≤ τ := hτmem.1
  have hτH : τ ≤ blockH N := le_trans hτmem.2 hlen
  have hjl : j ∈ (es[l]).labels := by
    rw [hlab]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hjout : ∀ s ∈ Ico 0 τ, j ∉ blockActive b es s := by
    intro s hs hmem
    rw [mem_blockActive_iff'] at hmem
    rcases hmem with h0 | ⟨e'', he'', hts, hje⟩
    · exact Finset.disjoint_left.1 hdisj (by rw [mem_activePrefix_iff]; exact Or.inl h0) hjl
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he''
      have hkl : k < l := by
        by_contra hcon
        rcases Nat.lt_or_eq_of_le (not_lt.1 hcon) with hlk | hlk
        · have := (hes.1 k hk).2.2.2.2.1 l hlk hl
          have := hs.2
          linarith
        · subst hlk
          have := hs.2
          linarith
      have hmem_take : (es[k]) ∈ es.take l :=
        List.mem_iff_getElem.2 ⟨k, by simp [List.length_take]; omega, by simp [List.getElem_take]⟩
      exact Finset.disjoint_left.1 hdisj (by rw [mem_activePrefix_iff]; exact Or.inr ⟨es[k], hmem_take, hje⟩) hjl
  have hgj : ∀ s ∈ Ico 0 τ, ‖(blockPath b s j).2 - (blockInitial b j).2‖ ≤ |b.C₀| * blockH N := by
    intro s hs
    have h := hes.2.1 s ⟨hs.1, le_trans hs.2.le hτmem.2⟩ j (hjout s hs)
    exact le_trans h (mul_le_mul_of_nonneg_right (le_abs_self _) hH.le)
  have hgτ : ‖(blockPath b τ j).2 - (blockInitial b j).2‖ ≤ |b.C₀| * blockH N :=
    endpoint_drift (fun s => (blockPath b s j).2) (blockPath_snd_cont b hg j) τ hτ0 _
      (mul_nonneg (abs_nonneg _) hH.le) hgj
  have hdr : ‖(blockPath b τ j).1 - (blockInitial b j).1 - τ • (blockInitial b j).2‖ ≤
      (|b.C₀| * blockH N) * τ :=
    drift_bound (fun s => (blockPath b s j).1) (fun s => (blockPath b s j).2)
      (fun s => blockPath_fst_deriv b hg j s) τ hτ0 _ hgj
  -- the endpoint position estimate of `j` and the decomposition of the factor at `i`
  have hdz : ‖(blockPath b τ i).1 - τ • (blockPath b τ i).2 - (blockInitial b j).1‖ ≤ 4 * (blockH N * bumpW b.δ N) := by
    have key : (blockPath b τ i).1 - τ • (blockPath b τ i).2 - (blockInitial b j).1 =
        ((blockPath b τ i).1 - (blockPath b τ j).1) +
        (((blockPath b τ j).1 - (blockInitial b j).1 - τ • (blockInitial b j).2) -
          τ • ((blockPath b τ j).2 - (blockInitial b j).2)) +
        τ • ((blockPath b τ j).2 - (blockPath b τ i).2) := by
      simp only [smul_sub]
      abel
    rw [key]
    have h1 : ‖(blockPath b τ i).1 - (blockPath b τ j).1‖ ≤ blockH N * bumpW b.δ N :=
      le_trans (by simpa [pairDist] using hdist) hgR
    have h2 : ‖τ • ((blockPath b τ j).2 - (blockInitial b j).2)‖ ≤ blockH N * bumpW b.δ N := by
      rw [norm_smul, Real.norm_of_nonneg hτ0]
      have := mul_le_mul hτH hgτ (norm_nonneg _) hH.le
      have hW' : |b.C₀| * blockH N ≤ bumpW b.δ N := hsmallW
      nlinarith
    have h3 : ‖τ • ((blockPath b τ j).2 - (blockPath b τ i).2)‖ ≤ blockH N * bumpW b.δ N := by
      rw [norm_smul, Real.norm_of_nonneg hτ0, norm_sub_rev]
      have hs' : ‖(blockPath b τ i).2 - (blockPath b τ j).2‖ ≤ bumpW b.δ N := by
        simpa [pairSpeed] using hspeed
      have := mul_le_mul hτH hs' (norm_nonneg _) hH.le
      linarith
    have h4 : ‖(blockPath b τ j).1 - (blockInitial b j).1 - τ • (blockInitial b j).2 -
        τ • ((blockPath b τ j).2 - (blockInitial b j).2)‖ ≤ 2 * (blockH N * bumpW b.δ N) := by
      have := norm_sub_le ((blockPath b τ j).1 - (blockInitial b j).1 - τ • (blockInitial b j).2)
        (τ • ((blockPath b τ j).2 - (blockInitial b j).2))
      have h5 : (|b.C₀| * blockH N) * τ ≤ blockH N * bumpW b.δ N :=
        calc (|b.C₀| * blockH N) * τ ≤ bumpW b.δ N * blockH N := mul_le_mul hsmallW hτH hτ0 hW.le
          _ = blockH N * bumpW b.δ N := mul_comm _ _
      linarith
    have := norm_add_le (((blockPath b τ i).1 - (blockPath b τ j).1) +
        (((blockPath b τ j).1 - (blockInitial b j).1 - τ • (blockInitial b j).2) -
          τ • ((blockPath b τ j).2 - (blockInitial b j).2)))
        (τ • ((blockPath b τ j).2 - (blockPath b τ i).2))
    have := norm_add_le ((blockPath b τ i).1 - (blockPath b τ j).1)
        (((blockPath b τ j).1 - (blockInitial b j).1 - τ • (blockInitial b j).2) -
          τ • ((blockPath b τ j).2 - (blockInitial b j).2))
    linarith
  have hA : ψ (aV b j τ (blockPath b τ i).1 (blockPath b τ i).2) = 1 := by
    apply hψ.2.2.1
    unfold aV
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hHW.le), inv_mul_le_iff₀ hHW]
    nlinarith [hdz]
  have hB : ψ (bV b j (blockPath b τ i).2) = 1 := by
    apply hψ.2.2.1
    unfold bV
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hW.le), inv_mul_le_iff₀ hW]
    have hs' : ‖(blockPath b τ i).2 - (blockPath b τ j).2‖ ≤ bumpW b.δ N := by
      simpa [pairSpeed] using hspeed
    have e : (blockPath b τ i).2 - (blockInitial b j).2 =
        ((blockPath b τ i).2 - (blockPath b τ j).2) + ((blockPath b τ j).2 - (blockInitial b j).2) := by
      abel
    have := norm_add_le ((blockPath b τ i).2 - (blockPath b τ j).2)
        ((blockPath b τ j).2 - (blockInitial b j).2)
    rw [e]
    nlinarith
  exact ⟨hA, hB⟩

/-- (BE3) Separation and plateau (deterministic, `N ≥ N₀(C₀)`), `ψ` an `EntryBump`, valid trace:
(a) the bump of an entry `e'` vanishes at every label `l` of ANOTHER launch group that satisfies the velocity guard on `[0,u]`;
(b) for an encounter entry `e = (i,j)` triggered at `τ = e.time`: both `ψ`-factors at `i` equal `1`. -/
theorem bump_separation_plateau (δ C₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (ψ : Pos → ℝ) (hψ : EntryBump ψ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.C₀ = C₀ → b.initial ∈ goodInitial b.δ b.σ → b.len ≤ blockH N → ∀ es, EntryTraceValid b es →
      (∀ e' ∈ es, ∀ u ∈ Icc 0 b.len, ∀ l, (∀ s ∈ Icc 0 u, ‖(blockPath b s l).2-(blockInitial b l).2‖ ≤ b.C₀*blockH N) →
        ¬ sameLaunchGroup b.δ (blockInitial b) l (causeLabel e'.cause) →
        encounterBump ψ b [e'] u (blockPath b u l) = 0) ∧
      (∀ e ∈ es, ∀ i j, e.cause = EntryCause.encounter i j →
        ψ (((blockH N*bumpW δ N)⁻¹) • ((blockPath b e.time i).1-e.time • (blockPath b e.time i).2-(blockInitial b j).1)) = 1 ∧
        ψ ((bumpW δ N)⁻¹ • ((blockPath b e.time i).2-(blockInitial b j).2)) = 1) := by
  obtain ⟨N₀, hN₀⟩ := scale_small δ hδ hδ' (1/(|C₀|+2)) (by positivity)
  refine ⟨N₀, fun N hNN b hδb hCb hg hlen es hes => ?_⟩
  obtain ⟨hN1, hq, hLq⟩ := hN₀ N hNN
  subst hδb hCb
  have hW : 0 < bumpW b.δ N := (bump_scales_pos b hN1).1
  have hH0 : 0 < blockH N := (bump_scales_pos b hN1).2
  have hq0 : 0 ≤ (N:ℝ)^(-(1/12 - b.δ/100)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hH := blockH_eq_q_mul_bumpW b.δ N hN1
  have hCq := C0_mul_le_one b.C₀ _ hq0 hq
  have hsmallW : |b.C₀| * blockH N ≤ bumpW b.δ N := by
    rw [hH]
    calc |b.C₀| * ((N:ℝ)^(-(1/12 - b.δ/100)) * bumpW b.δ N)
        = (|b.C₀| * (N:ℝ)^(-(1/12 - b.δ/100))) * bumpW b.δ N := by ring
      _ ≤ 1 * bumpW b.δ N := mul_le_mul_of_nonneg_right hCq hW.le
      _ = bumpW b.δ N := one_mul _
  have hsmall : b.C₀ * blockH N ≤ bumpW b.δ N :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) hH0.le) hsmallW
  have hε1 : 1/(|b.C₀|+2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [abs_nonneg b.C₀]
  have hgR : groupRadius N ≤ blockH N * bumpW b.δ N := by
    unfold groupRadius
    rw [spacingD_eq_blockH_sq]
    have hL1 : logScale N * (N:ℝ)^(-(1/12 - b.δ/100)) ≤ 1 := le_trans hLq hε1
    have hqW : blockH N = (N:ℝ)^(-(1/12 - b.δ/100)) * bumpW b.δ N := hH
    have e : logScale N * blockH N ^ 2 = (logScale N * (N:ℝ)^(-(1/12 - b.δ/100))) * (blockH N * bumpW b.δ N) := by
      rw [hqW]; ring
    rw [e]
    have hpos : 0 ≤ blockH N * bumpW b.δ N := (mul_pos hH0 hW).le
    nlinarith [mul_le_mul_of_nonneg_right hL1 hpos]
  refine ⟨fun e' he' u hu l hguard hnot => ?_, fun e he i j hcause => ?_⟩
  · exact sepA_entry ψ hψ b hg hN1 hsmall e' u hu.1 (le_trans hu.2 hlen) l hguard hnot
  · obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 he
    exact sepB_entry ψ hψ b hg hN1 hsmallW hgR es hes hlen l hl i j hcause

end RepulsiveChaos.BlockTestSplit
