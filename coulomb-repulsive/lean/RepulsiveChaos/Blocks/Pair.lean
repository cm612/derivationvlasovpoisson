module
public import RepulsiveChaos.Blocks.Exterior
public import RepulsiveChaos.Blocks.Dwell
public import RepulsiveChaos.Blocks.Score
public import RepulsiveChaos.Blocks.Entries.Basic

/-! Single-pair impulse and work bounds on the window before activation (RC6 pieces). -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal
open Filter Topology

/-- The position of label `j` has derivative equal to its velocity (from the ODE of the good path). -/
lemma blockPath_pos_hasDeriv {N : ℕ} (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (j : Fin N) (u : ℝ) :
    HasDerivAt (fun s => (blockPath b s j).1) ((blockPath b u j).2) u := by
  have h := (blockPath_regular b hg).2.2 u
  have h3 := hasDerivAt_pi.1 h j
  exact (hasFDerivAt_fst).comp_hasDerivAt u h3

/-- The velocity of label `j` along the good path is continuous in time. -/
lemma blockPath_vel_continuous {N : ℕ} (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (j : Fin N) : Continuous (fun u => (blockPath b u j).2) :=
  continuous_snd.comp ((continuous_apply j).comp (blockPath_regular b hg).1)

/-- (single pair, RC6 piece) The pair impulse of two labels that are both inactive on a window
starting at `a` is at most `8 s²/U`, when their initial relative speed is at least `U` and
`8 C₀ H ≤ U`. The window ends at the supremum of the both-inactive set in `[a,v]`. -/
theorem pair_window_impulse {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (hg : b.initial ∈ goodInitial b.δ b.σ) (hes : EntryTraceValid b es) (hlen : b.len ≤ blockH N)
    (hσ0 : 0 < b.σ) (hσ1 : b.σ < 1) (hN : 2 ≤ N) (i j : Fin N) (a v U : ℝ)
    (ha : a ∈ Icc 0 b.len) (hav : a ≤ v) (hv : v ≤ b.len) (hU : 0 < U)
    (hspeed : U ≤ pairSpeed (blockInitial b) i j) (hsmall : 8 * (b.C₀ * blockH N) ≤ U) :
    (∫ u in Icc a v, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
        physicalPairForce b.δ b.σ (blockPath b u) i j else 0) ≤ 8*(scatterS b.δ N)^2/U := by
  have hN1 : 1 ≤ N := by omega
  have hε : 0 < coreRadius b.δ N := by unfold coreRadius; positivity
  have hFm : Measurable (fun u : ℝ => physicalPairForce b.δ b.σ (blockPath b u) i j) :=
    physicalPairForce_measurable b hN1 hσ0 hσ1 i j
  have hFb : ∀ u, 0 ≤ physicalPairForce b.δ b.σ (blockPath b u) i j ∧
      physicalPairForce b.δ b.σ (blockPath b u) i j ≤ charge N * (coreRadius b.δ N)^(-2:ℝ) :=
    fun u => physicalPairForce_le b.δ b.σ hε hσ0 hσ1 (blockPath b u) i j
  have hK0 : 0 ≤ charge N * (coreRadius b.δ N)^(-2:ℝ) :=
    mul_nonneg (by unfold charge; positivity) (Real.rpow_nonneg hε.le _)
  have hSm : MeasurableSet {u : ℝ | i ∉ blockActive b es u ∧ j ∉ blockActive b es u} :=
    (measurableSet_mem_blockActive b es i).compl.inter (measurableSet_mem_blockActive b es j).compl
  have hPm : Measurable (fun u : ℝ => if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
      physicalPairForce b.δ b.σ (blockPath b u) i j else 0) :=
    Measurable.ite hSm hFm measurable_const
  have hPb : ∀ u, 0 ≤ (if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
      physicalPairForce b.δ b.σ (blockPath b u) i j else 0) ∧
      (if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
      physicalPairForce b.δ b.σ (blockPath b u) i j else 0) ≤ charge N * (coreRadius b.δ N)^(-2:ℝ) := by
    intro u
    by_cases hc : i ∉ blockActive b es u ∧ j ∉ blockActive b es u
    · rw [if_pos hc]; exact hFb u
    · rw [if_neg hc]; exact ⟨le_refl _, hK0⟩
  have hPI : IntegrableOn (fun u : ℝ => if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
      physicalPairForce b.δ b.σ (blockPath b u) i j else 0) (Icc 0 v) :=
    integrableOn_of_meas_bdd hPm (fun u => (hPb u).1) (fun u => (hPb u).2) v
  have hFI : IntegrableOn (fun u : ℝ => physicalPairForce b.δ b.σ (blockPath b u) i j) (Icc 0 v) :=
    integrableOn_of_meas_bdd hFm (fun u => (hFb u).1) (fun u => (hFb u).2) v
  by_cases ha' : i ∉ blockActive b es a ∧ j ∉ blockActive b es a
  · -- window case: the both-inactive set in [a,v] is an initial segment; let `vs` be its supremum
    have hEne : (Icc a v ∩ {u : ℝ | i ∉ blockActive b es u ∧ j ∉ blockActive b es u}).Nonempty :=
      ⟨a, ⟨⟨le_refl a, hav⟩, ha'⟩⟩
    have hEbdd : BddAbove (Icc a v ∩ {u : ℝ | i ∉ blockActive b es u ∧ j ∉ blockActive b es u}) :=
      ⟨v, fun x hx => hx.1.2⟩
    obtain ⟨vs, hvs⟩ : ∃ vs, vs = sSup (Icc a v ∩ {u : ℝ | i ∉ blockActive b es u ∧ j ∉ blockActive b es u}) :=
      ⟨_, rfl⟩
    have hvs_le : vs ≤ v := by rw [hvs]; exact csSup_le hEne (fun x hx => hx.1.2)
    have hvs_ge : a ≤ vs := by rw [hvs]; exact le_csSup hEbdd ⟨⟨le_refl a, hav⟩, ha'⟩
    have hlt : ∀ u, a ≤ u → u < vs → (i ∉ blockActive b es u ∧ j ∉ blockActive b es u) := by
      intro u _ hult
      rw [hvs] at hult
      obtain ⟨x, hx, hux⟩ := exists_lt_of_lt_csSup hEne hult
      exact ⟨fun h => hx.2.1 (blockActive_mono b es hux.le h), fun h => hx.2.2 (blockActive_mono b es hux.le h)⟩
    have hgt : ∀ u, vs < u → u ≤ v → ¬ (i ∉ blockActive b es u ∧ j ∉ blockActive b es u) := by
      intro u h1 h2 hS
      have hmem : u ∈ Icc a v ∩ {u : ℝ | i ∉ blockActive b es u ∧ j ∉ blockActive b es u} :=
        ⟨⟨by linarith, h2⟩, hS⟩
      have hle : u ≤ sSup (Icc a v ∩ {u : ℝ | i ∉ blockActive b es u ∧ j ∉ blockActive b es u}) :=
        le_csSup hEbdd hmem
      rw [← hvs] at hle
      linarith
    have hwbd : ∀ u, 0 ≤ u → u ≤ v → (i ∉ blockActive b es u ∧ j ∉ blockActive b es u) →
        ‖((blockPath b u i).2 - (blockPath b u j).2) - ((blockInitial b i).2 - (blockInitial b j).2)‖ ≤ U/4 := by
      intro u hu0 huv hS
      have hu : u ∈ Icc 0 b.len := ⟨hu0, le_trans huv hv⟩
      have h1 := hes.2.1 u hu i hS.1
      have h2 := hes.2.1 u hu j hS.2
      have e : ((blockPath b u i).2 - (blockPath b u j).2) - ((blockInitial b i).2 - (blockInitial b j).2)
          = ((blockPath b u i).2 - (blockInitial b i).2) - ((blockPath b u j).2 - (blockInitial b j).2) := by
        abel
      rw [e]
      have n := norm_sub_le ((blockPath b u i).2 - (blockInitial b i).2) ((blockPath b u j).2 - (blockInitial b j).2)
      linarith
    have hwIcc : ∀ u ∈ Icc a vs,
        ‖((blockPath b u i).2 - (blockPath b u j).2) - ((blockInitial b i).2 - (blockInitial b j).2)‖ ≤ U/4 := by
      intro u hu
      rcases lt_or_eq_of_le hu.2 with hult | hueq
      · exact hwbd u (le_trans ha.1 hu.1) (le_trans hu.2 hvs_le) (hlt u hu.1 hult)
      · rw [hueq]
        rcases eq_or_lt_of_le hvs_ge with hae | hlt'
        · rw [← hae]; exact hwbd a ha.1 hav ha'
        · have hcont : Continuous (fun x : ℝ =>
              ‖((blockPath b x i).2 - (blockPath b x j).2) - ((blockInitial b i).2 - (blockInitial b j).2)‖) :=
            (((blockPath_vel_continuous b hg i).sub (blockPath_vel_continuous b hg j)).sub
              continuous_const).norm
          have hlim := (hcont.tendsto vs).mono_left (nhdsWithin_le_nhds (s := Iio vs))
          apply le_of_tendsto hlim
          filter_upwards [Ioo_mem_nhdsLT hlt'] with x hx
          exact hwbd x (le_trans ha.1 hx.1.le) (le_trans hx.2.le hvs_le) (hlt x hx.1.le hx.2)
    have hPIc : IntegrableOn (fun u : ℝ => if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
        physicalPairForce b.δ b.σ (blockPath b u) i j else 0) (Icc a v) :=
      hPI.mono_set (Icc_subset_Icc ha.1 le_rfl)
    have hPIa : IntegrableOn (fun u : ℝ => if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
        physicalPairForce b.δ b.σ (blockPath b u) i j else 0) (Icc a vs) :=
      hPI.mono_set (Icc_subset_Icc ha.1 hvs_le)
    have hPIb : IntegrableOn (fun u : ℝ => if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
        physicalPairForce b.δ b.σ (blockPath b u) i j else 0) (Ioc vs v) :=
      hPI.mono_set ((Ioc_subset_Icc_self).trans (Icc_subset_Icc (le_trans ha.1 hvs_ge) le_rfl))
    have hdisj : Disjoint (Icc a vs) (Ioc vs v) :=
      Set.disjoint_left.2 (fun x hx hx' => (not_lt.2 hx.2) hx'.1)
    have hsplit : (∫ u in Icc a v, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
        physicalPairForce b.δ b.σ (blockPath b u) i j else 0) =
        (∫ u in Icc a vs, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
          physicalPairForce b.δ b.σ (blockPath b u) i j else 0) +
        ∫ u in Ioc vs v, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
          physicalPairForce b.δ b.σ (blockPath b u) i j else 0 := by
      rw [← Icc_union_Ioc_eq_Icc hvs_ge hvs_le, setIntegral_union hdisj measurableSet_Ioc hPIa hPIb]
    have hIoc0 : (∫ u in Ioc vs v, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
        physicalPairForce b.δ b.σ (blockPath b u) i j else 0) = 0 := by
      have h0 : (∫ u in Ioc vs v, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
          physicalPairForce b.δ b.σ (blockPath b u) i j else 0) = ∫ u in Ioc vs v, (0:ℝ) :=
        setIntegral_congr_fun measurableSet_Ioc (fun u hu => if_neg (hgt u hu.1 hu.2))
      rw [h0, integral_zero]
    have hIcc : (∫ u in Icc a vs, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
        physicalPairForce b.δ b.σ (blockPath b u) i j else 0) ≤
        ∫ u in Icc a vs, physicalPairForce b.δ b.σ (blockPath b u) i j :=
      setIntegral_mono_on hPIa (hFI.mono_set (Icc_subset_Icc ha.1 hvs_le)) measurableSet_Icc (fun u _ => by
        by_cases hc : i ∉ blockActive b es u ∧ j ∉ blockActive b es u
        · rw [if_pos hc]
        · rw [if_neg hc]; exact (hFb u).1)
    have hRC5 := pair_pass_impulse b.δ b.σ hN hσ0.le hσ1.le U hU
      (fun u => (blockPath b u i).1 - (blockPath b u j).1)
      (fun u => (blockPath b u i).2 - (blockPath b u j).2)
      ((blockInitial b i).2 - (blockInitial b j).2)
      (by unfold pairSpeed at hspeed; exact hspeed) a vs hvs_ge
      (fun u _ => (blockPath_pos_hasDeriv b hg i u).sub (blockPath_pos_hasDeriv b hg j u))
      (fun u hu => hwIcc u hu)
    have hFeq : (∫ u in Icc a vs, physicalPairForce b.δ b.σ (blockPath b u) i j) =
        ∫ u in Icc a vs, charge N * ‖coreForce (coreRadius b.δ N) b.σ
          ((blockPath b u i).1 - (blockPath b u j).1)‖ := rfl
    rw [hsplit, hIoc0, add_zero]
    exact hIcc.trans ((le_of_eq hFeq).trans hRC5)
  · -- no window: the pair is never simultaneously inactive at a, hence never on [a,v]
    have hPz : ∀ u ∈ Icc a v, (if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
        physicalPairForce b.δ b.σ (blockPath b u) i j else 0) = 0 := by
      intro u hu
      rw [if_neg]
      intro hS
      apply ha'
      exact ⟨fun h => hS.1 (blockActive_mono b es hu.1 h), fun h => hS.2 (blockActive_mono b es hu.1 h)⟩
    have h0 : (∫ u in Icc a v, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
        physicalPairForce b.δ b.σ (blockPath b u) i j else 0) = ∫ u in Icc a v, (0:ℝ) :=
      setIntegral_congr_fun measurableSet_Icc hPz
    rw [h0, integral_zero]
    exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hU.le

/-- (single pair work, RC6 piece) With the score difference bound `hsc` (constant `C4 ≥ 0`, from
`score_difference_bound`) and the initial relative speed at most `X`, the work of a label pair on
its window before activation is at most `C4 · min(1, gR + X + U/4) · 8 s²/U`. -/
theorem pair_window_work {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (hg : b.initial ∈ goodInitial b.δ b.σ) (hes : EntryTraceValid b es) (hlen : b.len ≤ blockH N)
    (hσ0 : 0 < b.σ) (hσ1 : b.σ < 1) (hN : 2 ≤ N) (i j : Fin N) (a v U X C4 T pad : ℝ)
    (ha : a ∈ Icc 0 b.len) (hav : a ≤ v) (hv : v ≤ b.len) (hU : 0 < U)
    (hspeed : U ≤ pairSpeed (blockInitial b) i j) (hX : pairSpeed (blockInitial b) i j ≤ X)
    (hsmall : 8 * (b.C₀ * blockH N) ≤ U) (hC4 : 0 ≤ C4)
    (hsc : ∀ t ∈ paddedWindow T pad, ∀ z z' : Phase,
      ‖score b.f t z - score b.f t z'‖ ≤ C4 * min 1 (‖z.1-z'.1‖+‖z.2-z'.2‖))
    (ht : ∀ u ∈ Icc 0 b.len, b.t₀ + u ∈ paddedWindow T pad) :
    (∫ u in Icc a v, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        pairDist (blockPath b u) i j ≤ groupRadius N then
        |inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
          (score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j))| else 0) ≤
      C4 * min 1 (groupRadius N + X + U/4) * (8*(scatterS b.δ N)^2/U) := by
  have hN1 : 1 ≤ N := by omega
  have hε : 0 < coreRadius b.δ N := by unfold coreRadius; positivity
  have hcharge : 0 ≤ charge N := by unfold charge; positivity
  have hG0 : 0 ≤ groupRadius N := by
    unfold groupRadius logScale spacingD
    have hNR : (2:ℝ) ≤ N := by exact_mod_cast hN
    exact mul_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg (by linarith) _)
  have hm0 : 0 ≤ min 1 (groupRadius N + X + U/4) := le_min zero_le_one (by linarith)
  have hFm : Measurable (fun u : ℝ => physicalPairForce b.δ b.σ (blockPath b u) i j) :=
    physicalPairForce_measurable b hN1 hσ0 hσ1 i j
  have hFb : ∀ u, 0 ≤ physicalPairForce b.δ b.σ (blockPath b u) i j ∧
      physicalPairForce b.δ b.σ (blockPath b u) i j ≤ charge N * (coreRadius b.δ N)^(-2:ℝ) :=
    fun u => physicalPairForce_le b.δ b.σ hε hσ0 hσ1 (blockPath b u) i j
  have hK0 : 0 ≤ charge N * (coreRadius b.δ N)^(-2:ℝ) :=
    mul_nonneg hcharge (Real.rpow_nonneg hε.le _)
  have hSm : MeasurableSet {u : ℝ | i ∉ blockActive b es u ∧ j ∉ blockActive b es u} :=
    (measurableSet_mem_blockActive b es i).compl.inter (measurableSet_mem_blockActive b es j).compl
  have hPm : Measurable (fun u : ℝ => if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
      physicalPairForce b.δ b.σ (blockPath b u) i j else 0) :=
    Measurable.ite hSm hFm measurable_const
  have hPb : ∀ u, 0 ≤ (if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
      physicalPairForce b.δ b.σ (blockPath b u) i j else 0) ∧
      (if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
      physicalPairForce b.δ b.σ (blockPath b u) i j else 0) ≤ charge N * (coreRadius b.δ N)^(-2:ℝ) := by
    intro u
    by_cases hc : i ∉ blockActive b es u ∧ j ∉ blockActive b es u
    · rw [if_pos hc]; exact hFb u
    · rw [if_neg hc]; exact ⟨le_refl _, hK0⟩
  have hPI : IntegrableOn (fun u : ℝ => if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
      physicalPairForce b.δ b.σ (blockPath b u) i j else 0) (Icc a v) :=
    (integrableOn_of_meas_bdd hPm (fun u => (hPb u).1) (fun u => (hPb u).2) v).mono_set
      (Icc_subset_Icc ha.1 le_rfl)
  -- velocity bound on the both-inactive set
  have hvel : ∀ u, 0 ≤ u → u ≤ v → (i ∉ blockActive b es u ∧ j ∉ blockActive b es u) →
      ‖(blockPath b u i).2 - (blockPath b u j).2‖ ≤ X + U/4 := by
    intro u hu0 huv hS
    have hu : u ∈ Icc 0 b.len := ⟨hu0, le_trans huv hv⟩
    have h1 := hes.2.1 u hu i hS.1
    have h2 := hes.2.1 u hu j hS.2
    have e : (blockPath b u i).2 - (blockPath b u j).2
        = (((blockPath b u i).2 - (blockPath b u j).2) - ((blockInitial b i).2 - (blockInitial b j).2))
          + ((blockInitial b i).2 - (blockInitial b j).2) := by abel
    rw [e]
    have n := norm_add_le (((blockPath b u i).2 - (blockPath b u j).2) - ((blockInitial b i).2 - (blockInitial b j).2))
      ((blockInitial b i).2 - (blockInitial b j).2)
    have hw : ‖((blockPath b u i).2 - (blockPath b u j).2) - ((blockInitial b i).2 - (blockInitial b j).2)‖ ≤ U/4 := by
      have e2 : ((blockPath b u i).2 - (blockPath b u j).2) - ((blockInitial b i).2 - (blockInitial b j).2)
          = ((blockPath b u i).2 - (blockInitial b i).2) - ((blockPath b u j).2 - (blockInitial b j).2) := by
        abel
      rw [e2]
      have n2 := norm_sub_le ((blockPath b u i).2 - (blockInitial b i).2) ((blockPath b u j).2 - (blockInitial b j).2)
      linarith
    have hX' : ‖(blockInitial b i).2 - (blockInitial b j).2‖ ≤ X := by
      unfold pairSpeed at hX; exact hX
    linarith
  have hRHSint : IntegrableOn (fun u : ℝ => C4 * min 1 (groupRadius N + X + U/4) * (if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
      physicalPairForce b.δ b.σ (blockPath b u) i j else 0)) (Icc a v) :=
    Integrable.const_mul hPI _
  calc (∫ u in Icc a v, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        pairDist (blockPath b u) i j ≤ groupRadius N then
        |inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
          (score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j))| else 0)
      ≤ ∫ u in Icc a v, C4 * min 1 (groupRadius N + X + U/4) * (if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
          physicalPairForce b.δ b.σ (blockPath b u) i j else 0) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun u => ?_)) hRHSint
          ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall (fun u hu => ?_)))
        · dsimp only
          by_cases hc : i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N
          · rw [if_pos hc]; exact abs_nonneg _
          · rw [if_neg hc]; exact le_refl _
        · dsimp only
          have hu0 : 0 ≤ u := le_trans ha.1 hu.1
          have hub : u ≤ b.len := le_trans hu.2 hv
          by_cases hc : i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N
          · have hS : i ∉ blockActive b es u ∧ j ∉ blockActive b es u := ⟨hc.1, hc.2.1⟩
            rw [if_pos hc, if_pos hS]
            have hx : ‖charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1)‖
                = physicalPairForce b.δ b.σ (blockPath b u) i j := by
              rw [norm_smul, Real.norm_of_nonneg hcharge]; rfl
            have hd : ‖(blockPath b u i).1-(blockPath b u j).1‖ ≤ groupRadius N := hc.2.2
            have hvl := hvel u hu0 hu.2 hS
            have hmin : min 1 (‖(blockPath b u i).1-(blockPath b u j).1‖ + ‖(blockPath b u i).2-(blockPath b u j).2‖)
                ≤ min 1 (groupRadius N + X + U/4) :=
              min_le_min le_rfl (by linarith)
            have hy : ‖score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j)‖
                ≤ C4 * min 1 (groupRadius N + X + U/4) :=
              le_trans (hsc (b.t₀+u) (ht u ⟨hu0, hub⟩) (blockPath b u i) (blockPath b u j))
                (mul_le_mul_of_nonneg_left hmin hC4)
            calc |inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
                  (score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j))|
                ≤ ‖charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1)‖ *
                    ‖score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j)‖ :=
                  abs_real_inner_le_norm _ _
              _ ≤ physicalPairForce b.δ b.σ (blockPath b u) i j * (C4 * min 1 (groupRadius N + X + U/4)) :=
                  mul_le_mul (le_of_eq hx) hy (norm_nonneg _) (hFb u).1
              _ = C4 * min 1 (groupRadius N + X + U/4) * physicalPairForce b.δ b.σ (blockPath b u) i j := by ring
          · rw [if_neg hc]
            exact mul_nonneg (mul_nonneg hC4 hm0) (hPb u).1
    _ = C4 * min 1 (groupRadius N + X + U/4) * ∫ u in Icc a v, (if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
          physicalPairForce b.δ b.σ (blockPath b u) i j else 0) := integral_const_mul _ _
    _ ≤ C4 * min 1 (groupRadius N + X + U/4) * (8*(scatterS b.δ N)^2/U) :=
        mul_le_mul_of_nonneg_left (pair_window_impulse b es hg hes hlen hσ0 hσ1 hN i j a v U ha hav hv hU hspeed hsmall)
          (mul_nonneg hC4 hm0)

end RepulsiveChaos
