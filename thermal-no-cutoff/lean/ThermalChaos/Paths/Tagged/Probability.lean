module
public import ThermalChaos.Paths.Tagged.Crossing
public import ThermalChaos.Chaos.CommonEvent
public import ThermalChaos.Paths.Force.Radial
public import ThermalChaos.Stop.Time.InitialCover
public import ThermalChaos.Stop.Shared.MarkPairBound
public import ThermalChaos.Stop.Shared.MarkLaw
public import ThermalChaos.Partition.Marked
public import ThermalChaos.Infra.Flow

/-! Tagged probability (`tagged_probability`, TeX L856-886, T7c).  The transfer estimate `tagged_transfer` enters
only through the proposition `TaggedTransfer` (defined here, so as not to import `Paths.Encounters`).
Helpers carry the prefix `tq_`. -/

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set ProbabilityTheory
open scoped ENNReal

/-- The conclusion of `tagged_transfer` (`E[1_𝒢 Y(Z(t))] ≤ C(N b² + N^{-1/6})`), as a proposition. -/
def TaggedTransfer (g : Geometry) (s : Sign) (β Cρ a A T : ℝ) : Prop :=
  ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t ∈ Icc 0 T, ∀ b : ℝ, 0 < b → b ≤ (N:ℝ)^(-(1/2 : ℝ)) →
        ∫⁻ Z in commonLevel g s a ρ A T N (Mstar κ N),
            ENNReal.ofReal (encounterSpeed g b (liveFlow g s t Z)) ∂initialLaw g β ρ N ≤
          ENNReal.ofReal (C * ((N:ℝ) * b^2 + (N:ℝ)^(-(1/6 : ℝ))))

theorem tq_survives_of_lifetime (g : Geometry) (s : Sign) {N : ℕ} (T : ℝ) (hT : 0 < T)
    (Z : Config g N) (h : ENNReal.ofReal T < lifetime g s Z) : survives g s T Z := by
  unfold lifetime at h
  obtain ⟨r, ⟨S, rfl, γ, htr⟩, hr⟩ := lt_sSup_iff.mp h
  exact ⟨hT.le, S, (ENNReal.ofReal_lt_ofReal_iff'.mp hr).1, γ, htr⟩

/-- Pair mass under the product of position laws (the radius-`r` version of `if_close_pair`). -/
theorem tq_pair_mass (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ (N : ℕ) (i j : Fin N), i ≠ j →
      ∀ r : ℝ, 0 < r →
        (Measure.pi fun _ : Fin N => mu g ρ) {X | pairDist g X i j ≤ r} ≤
          ENNReal.ofReal (C * r ^ 3) := by
  obtain ⟨C, hC, hball⟩ := PathsProofs.force_ball_mass g hg Cρ hCρ
  refine ⟨C, hC, ?_⟩
  intro ρ hρ N i j hij r hr
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  let W := fun x y : Position g => if distance g x.val y.val ≤ r then (1:ℝ≥0∞) else 0
  have hmW : Measurable (Function.uncurry W) := Measurable.ite
    (measurableSet_le (PathsProofs.force_distance_meas g) measurable_const) measurable_const measurable_const
  have hW (x : Position g) : (∫⁻ y, W x y ∂mu g ρ) ≤ ENNReal.ofReal (C * r ^ 3) := by
    have he (y : Position g) : W x y =
        {z : Position g | distance g x.val z.val ≤ r}.indicator (fun _ => 1 : Position g → ℝ≥0∞) y := by
      unfold W; rw [indicator_apply]; rfl
    simp_rw [he]
    rw [lintegral_indicator_const (measurableSet_le (PathsProofs.rowDistance_meas g x) measurable_const), one_mul]
    exact hball ρ hρ r hr x
  have hpair : (Measure.pi fun _ : Fin N => mu g ρ) {X | pairDist g X i j ≤ r} ≤
      ENNReal.ofReal (C * r ^ 3) := by
    have hh := StopProofs.mark_pair_two_free g Cρ ρ hρ (fun _ : Fin N → Position g => 1) W measurable_const hmW
      1 (ENNReal.ofReal (C * r ^ 3)) i j hij ∅ (fun _ => wrap g 0) (by simp) (by simp) ?_ hW
    · have he (X : Fin N → Position g) : W (X i) (X j) =
          {X : Fin N → Position g | pairDist g X i j ≤ r}.indicator (fun _ => 1 : (Fin N → Position g) → ℝ≥0∞) X := by
        unfold W; rw [indicator_apply]; rfl
      simp only [one_mul, StopProofs.markLawOn, Finset.notMem_empty, if_false] at hh
      change (∫⁻ X, W (X i) (X j) ∂(Measure.pi fun _ : Fin N => mu g ρ)) ≤ _ at hh
      simp_rw [he] at hh
      rw [lintegral_indicator_const (measurableSet_le (StopProofs.initial_pairDist_meas g N i j) measurable_const),
        one_mul] at hh
      exact hh
    · intro x
      have hprob := StopProofs.markLawOn_probability g Cρ ρ hρ (insert j (insert i ∅)) x
      rw [lintegral_const, one_mul]
      exact le_of_eq hprob.measure_univ
  exact hpair

/-- Initial pair mass under `initialLaw`. -/
theorem tq_initial_pair (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) (β : ℝ) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ (N : ℕ), 2 ≤ N →
      ∀ (i j : Fin N), i ≠ j → ∀ r : ℝ, 0 < r →
        initialLaw g β ρ N {Z | pairDist g (configPos Z) i j ≤ r} ≤ ENNReal.ofReal (C * r ^ 3) := by
  obtain ⟨C, hC, hp⟩ := tq_pair_mass g hg Cρ hCρ
  refine ⟨C, hC, fun ρ hρ N _hN i j hij r hr => ?_⟩
  have hmap := (markedLaw_facts g hg Cρ hCρ β hβ ρ hρ N 0 (fun _ => wrap g 0)).2.2
  have hmeas : Measurable (fun Z : Config g N => fun k : Fin N => (Z k).1) :=
    measurable_pi_iff.2 (fun k => measurable_fst.comp (measurable_pi_apply k))
  have hS : MeasurableSet {X : Fin N → Position g | pairDist g X i j ≤ r} :=
    measurableSet_le (StopProofs.initial_pairDist_meas g N i j) measurable_const
  calc initialLaw g β ρ N {Z | pairDist g (configPos Z) i j ≤ r}
      = (initialLaw g β ρ N).map (fun Z k => (Z k).1) {X | pairDist g X i j ≤ r} := by
        rw [Measure.map_apply hmeas hS]; rfl
    _ = Measure.pi (fun _ : Fin N => mu g ρ) {X | pairDist g X i j ≤ r} := by rw [hmap]
    _ ≤ ENNReal.ofReal (C * r ^ 3) := hp ρ hρ N i j hij r hr

/-- `tagged_probability` from the transfer estimate `TaggedTransfer` (TeX L856-886, T7c). -/
theorem tagged_probability_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A)
    (hloss : LossEstimate g s β Cρ a A) (T : ℝ) (hT : 0 < T)
    (htr : TaggedTransfer g s β Cρ a A T) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, 2 ≤ N → ∀ (i : Fin N) (b : ℝ), 0 < b →
        initialLaw g β ρ N {Z | taggedBad g s i T b Z} ≤
          ENNReal.ofReal (C * ((N:ℝ) * b^2 + (N:ℝ)^(-α))) := by
  obtain ⟨κ₁, hκ₁, hG⟩ := common_event_mass g hg s β Cρ a hβ hCρ hrow A hA hloss T hT
  obtain ⟨κ₂, hκ₂, hT'⟩ := htr
  have hκ : 0 < min κ₁ κ₂ := lt_min hκ₁ hκ₂
  obtain ⟨Cg, αg, hCg, hαg, N₁, hGb⟩ := hG (min κ₁ κ₂) hκ (min_le_left _ _)
  obtain ⟨CT, hCT, N₂, hTb⟩ := hT' (min κ₁ κ₂) hκ (min_le_right _ _)
  obtain ⟨Cp, hCp, hPb⟩ := tq_initial_pair g hg Cρ hCρ β hβ
  set α : ℝ := min αg (1/6) with hαdef
  have hα : 0 < α := lt_min hαg (by norm_num)
  have hαg' : α ≤ αg := min_le_left _ _
  have hα6 : α ≤ 1/6 := min_le_right _ _
  set N₃ : ℕ := max N₁ N₂ with hN₃
  set K : ℝ := 1 + 8 * Cp + 2 * CT * T + Cg + (N₃:ℝ)^α with hKdef
  have hK0 : 0 ≤ (N₃:ℝ)^α := by positivity
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 8 * Cp + 2 * CT * T + Cg := by
      have := mul_pos hCT hT; nlinarith
    linarith
  refine ⟨K, α, by linarith, hα, ?_⟩
  intro ρ heq N hN i b hb
  have hP := (laws_probability g hg s β Cρ hβ hCρ ρ heq N hN).1
  haveI := hP
  have hNpos : (0:ℝ) < N := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN1r : (1:ℝ) ≤ N := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hY0 : 0 ≤ (N:ℝ)^(-α) := Real.rpow_nonneg hNpos.le _
  have hX0 : 0 ≤ (N:ℝ) * b^2 := by positivity
  rcases lt_or_ge N N₃ with hsmall | hbig
  · -- small N: the probability is at most one and the constant dominates
    have hNle : (N:ℝ) ≤ (N₃:ℝ) := by exact_mod_cast hsmall.le
    have hpow : (N:ℝ)^α ≤ K := by
      have h1 : (N:ℝ)^α ≤ (N₃:ℝ)^α := Real.rpow_le_rpow hNpos.le hNle hα.le
      have h2 : 0 ≤ 1 + 8 * Cp + 2 * CT * T + Cg := by
        have := mul_pos hCT hT; nlinarith
      rw [hKdef]; linarith
    have hpos : 0 < (N:ℝ)^α := Real.rpow_pos_of_pos hNpos _
    have hone : 1 ≤ K * (N:ℝ)^(-α) := by
      rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv, le_div_iff₀ hpos, one_mul]
      exact hpow
    calc initialLaw g β ρ N {Z | taggedBad g s i T b Z} ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal (K * (N:ℝ)^(-α)) := ENNReal.one_le_ofReal.mpr hone
      _ ≤ ENNReal.ofReal (K * ((N:ℝ) * b^2 + (N:ℝ)^(-α))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  · -- large N
    have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hbig
    have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) hbig
    set x : ℝ := (N:ℝ)^(-(1/2:ℝ)) with hxdef
    have hxpos : 0 < x := Real.rpow_pos_of_pos hNpos _
    have hxx : x * x = (N:ℝ)⁻¹ := by
      rw [hxdef, ← Real.rpow_add hNpos, show -(1/2:ℝ) + -(1/2) = -1 by norm_num, Real.rpow_neg_one]
    have hNinv : (N:ℝ) * (N:ℝ)⁻¹ = 1 := mul_inv_cancel₀ hNpos.ne'
    have hx1 : x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1r (by norm_num)
    by_cases hb1 : b ≤ x
    swap
    · -- b > N^{-1/2}: N b² > 1, the bound is trivial
      push_neg at hb1
      have hbb : (N:ℝ)⁻¹ < b * b := by
        rw [← hxx]; exact mul_self_lt_mul_self hxpos.le hb1
      have h2 := mul_lt_mul_of_pos_left hbb hNpos
      have hNb : 1 < (N:ℝ) * b^2 := by
        calc (1:ℝ) = (N:ℝ) * (N:ℝ)⁻¹ := hNinv.symm
          _ < (N:ℝ) * (b * b) := h2
          _ = (N:ℝ) * b^2 := by ring
      have hbig1 : 1 ≤ K * ((N:ℝ) * b^2 + (N:ℝ)^(-α)) := by nlinarith
      calc initialLaw g β ρ N {Z | taggedBad g s i T b Z} ≤ 1 := prob_le_one
        _ ≤ ENNReal.ofReal (K * ((N:ℝ) * b^2 + (N:ℝ)^(-α))) := ENNReal.one_le_ofReal.mpr hbig1
    -- main case: b ≤ N^{-1/2}
    have hb1' : b ≤ 1 := hb1.trans hx1
    set G : Set (Config g N) := commonLevel g s a ρ A T N (Mstar (min κ₁ κ₂) N) with hGdef
    obtain ⟨-, hGm, hGsym, hlife, hGc, -⟩ := hGb ρ heq N hN1 hN G rfl
    have hsurvT : ∀ t ∈ Icc 0 T, ∀ Z ∈ G, survives g s t Z := fun t ht Z hZ =>
      FlowProofs.fe_survives_mono g s T t Z (tq_survives_of_lifetime g s T hT Z (hlife Z hZ)) ht
    have hflow : Measurable (fun p : ℝ × Config g N => liveFlow g s p.1 p.2) :=
      (flow_measurable g hg s N hN).2.1
    have hF : Measurable (fun p : Config g N × ℝ => ENNReal.ofReal (tg_row g b i (liveFlow g s p.2 p.1))) :=
      ENNReal.measurable_ofReal.comp ((tg_row_meas g b i).comp (hflow.comp measurable_swap))
    set H : Config g N → ℝ≥0∞ := fun Z => ∫⁻ t in Icc 0 T, ENNReal.ofReal (tg_row g b i (liveFlow g s t Z))
      with hHdef
    have hHm : Measurable H := hF.lintegral_prod_right'
    set Ginf : Config g N × ℝ → ℝ≥0∞ :=
      {p : Config g N × ℝ | p.1 ∈ G}.indicator (fun p => ENNReal.ofReal (tg_row g b i (liveFlow g s p.2 p.1)))
      with hGinfdef
    have hGinfm : Measurable Ginf := hF.indicator (hGm.preimage measurable_fst)
    have hGpt : ∀ (Z : Config g N) (t : ℝ), Ginf (Z, t) =
        G.indicator (fun Z => ENNReal.ofReal (tg_row g b i (liveFlow g s t Z))) Z := by
      intro Z t
      by_cases hZ : Z ∈ G
      · simp only [hGinfdef, Set.indicator_of_mem (show (Z, t) ∈ {p : Config g N × ℝ | p.1 ∈ G} from hZ),
          Set.indicator_of_mem hZ]
      · simp only [hGinfdef, Set.indicator_of_notMem (show (Z, t) ∉ {p : Config g N × ℝ | p.1 ∈ G} from hZ),
          Set.indicator_of_notMem hZ]
    have hfib : ∀ Z : Config g N, G.indicator H Z = ∫⁻ t in Icc 0 T, Ginf (Z, t) := by
      intro Z
      by_cases hZ : Z ∈ G
      · rw [indicator_of_mem hZ]
        show ∫⁻ t in Icc 0 T, ENNReal.ofReal (tg_row g b i (liveFlow g s t Z)) =
          ∫⁻ t in Icc 0 T, Ginf (Z, t)
        congr 1
        funext t
        rw [hGpt, indicator_of_mem hZ]
      · rw [indicator_of_notMem hZ]
        symm
        have h0 : ∀ t, Ginf (Z, t) = 0 := fun t => by rw [hGpt, indicator_of_notMem hZ]
        simp [h0]
    have hAE : AEMeasurable (Function.uncurry fun (Z : Config g N) (t : ℝ) => Ginf (Z, t))
        ((initialLaw g β ρ N).prod (volume.restrict (Icc 0 T))) := hGinfm.aemeasurable
    -- the Markov step on the crossing set
    set M₀ : Set (Config g N) := G ∩ {Z | ENNReal.ofReal b ≤ H Z} with hM₀def
    have hM₀m : MeasurableSet M₀ := hGm.inter (measurableSet_le measurable_const hHm)
    have hstep : ∀ t ∈ Icc 0 T, ∫⁻ Z, Ginf (Z, t) ∂(initialLaw g β ρ N) ≤
        ENNReal.ofReal b * ENNReal.ofReal (CT * ((N:ℝ) * b^2 + (N:ℝ)^(-(1/6 : ℝ)))) := by
      intro t ht
      have hG_t : ∫⁻ Z, Ginf (Z, t) ∂(initialLaw g β ρ N) =
          ∫⁻ Z in G, ENNReal.ofReal (tg_row g b i (liveFlow g s t Z)) ∂(initialLaw g β ρ N) := by
        rw [← lintegral_indicator hGm]
        exact lintegral_congr (fun Z => hGpt Z t)
      have hex := tp_exchange g hg s β Cρ hβ hCρ ρ heq N hN G hGm hGsym i t b hb (hsurvT t ht)
      have hbd := hTb ρ heq N hN2 hN t ht b hb hb1
      rw [hG_t]
      exact hex.trans_le (mul_le_mul_of_nonneg_left hbd zero_le)
    have hX0' : 0 ≤ CT * ((N:ℝ) * b^2 + (N:ℝ)^(-(1/6 : ℝ))) := mul_nonneg hCT.le (by positivity)
    have hμM₀ : ENNReal.ofReal b * initialLaw g β ρ N M₀ ≤
        ENNReal.ofReal b * ENNReal.ofReal (CT * ((N:ℝ) * b^2 + (N:ℝ)^(-(1/6 : ℝ))) * T) := by
      calc ENNReal.ofReal b * initialLaw g β ρ N M₀
          = ∫⁻ Z, M₀.indicator (fun _ => ENNReal.ofReal b) Z ∂(initialLaw g β ρ N) :=
            (lintegral_indicator_const hM₀m _).symm
        _ ≤ ∫⁻ Z, G.indicator H Z ∂(initialLaw g β ρ N) := by
            refine lintegral_mono (fun Z => ?_)
            by_cases hZ : Z ∈ M₀
            · rw [indicator_of_mem hZ, indicator_of_mem hZ.1]; exact hZ.2
            · rw [indicator_of_notMem hZ]; exact zero_le
        _ = ∫⁻ t in Icc 0 T, ∫⁻ Z, Ginf (Z, t) ∂(initialLaw g β ρ N) :=
            (lintegral_congr hfib).trans (lintegral_lintegral_swap hAE)
        _ ≤ ∫⁻ _t in Icc 0 T, ENNReal.ofReal b * ENNReal.ofReal (CT * ((N:ℝ) * b^2 + (N:ℝ)^(-(1/6 : ℝ)))) :=
            setLIntegral_mono' measurableSet_Icc (fun t ht => hstep t ht)
        _ = ENNReal.ofReal b * ENNReal.ofReal (CT * ((N:ℝ) * b^2 + (N:ℝ)^(-(1/6 : ℝ))) * T) := by
            rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_assoc, ← ENNReal.ofReal_mul hX0']
    have hb0 : ENNReal.ofReal b ≠ 0 := (ENNReal.ofReal_pos.mpr hb).ne'
    have hbtop : ENNReal.ofReal b ≠ ⊤ := ENNReal.ofReal_ne_top
    have hμ : initialLaw g β ρ N M₀ ≤
        ENNReal.ofReal (CT * ((N:ℝ) * b^2 + (N:ℝ)^(-(1/6 : ℝ))) * T) := by
      calc initialLaw g β ρ N M₀
          = (ENNReal.ofReal b)⁻¹ * (ENNReal.ofReal b * initialLaw g β ρ N M₀) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hb0 hbtop, one_mul]
        _ ≤ (ENNReal.ofReal b)⁻¹ * (ENNReal.ofReal b * ENNReal.ofReal
              (CT * ((N:ℝ) * b^2 + (N:ℝ)^(-(1/6 : ℝ))) * T)) :=
            mul_le_mul_of_nonneg_left hμM₀ zero_le
        _ = ENNReal.ofReal (CT * ((N:ℝ) * b^2 + (N:ℝ)^(-(1/6 : ℝ))) * T) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hb0 hbtop, one_mul]
    -- the initial pair set and the inclusion
    set A₁ : Set (Config g N) :=
      ⋃ j ∈ Finset.univ.filter (fun j => j ≠ i), {Z | pairDist g (configPos Z) i j ≤ 2 * b} with hA₁def
    have hsub : {Z | taggedBad g s i T b Z} ⊆ (A₁ ∪ Gᶜ) ∪ M₀ := by
      intro Z hZ
      by_cases hZG : Z ∈ G
      · by_cases hnear : ∃ j, j ≠ i ∧ pairDist g (configPos Z) i j ≤ 2 * b
        · obtain ⟨j, hji, hd⟩ := hnear
          exact Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, hd⟩))
        · push_neg at hnear
          refine Or.inr ⟨hZG, ?_⟩
          exact tp_crossing g hg s hN Z i T b hb (tq_survives_of_lifetime g s T hT Z (hlife Z hZG)) hnear hZ
      · exact Or.inl (Or.inr hZG)
    -- the initial pair bound
    have hA1 : initialLaw g β ρ N A₁ ≤ ENNReal.ofReal ((N:ℝ) * (Cp * (2 * b)^3)) := by
      calc initialLaw g β ρ N A₁
          ≤ ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
              initialLaw g β ρ N {Z | pairDist g (configPos Z) i j ≤ 2 * b} := measure_biUnion_finset_le _ _
        _ ≤ ∑ _j ∈ Finset.univ.filter (fun j => j ≠ i), ENNReal.ofReal (Cp * (2 * b)^3) :=
            Finset.sum_le_sum (fun j hj => hPb ρ heq.density N hN i j
              (Ne.symm (Finset.mem_filter.mp hj).2) (2 * b) (by positivity))
        _ ≤ ∑ _j : Fin N, ENNReal.ofReal (Cp * (2 * b)^3) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = ENNReal.ofReal ((N:ℝ) * (Cp * (2 * b)^3)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hGcb : initialLaw g β ρ N Gᶜ ≤ ENNReal.ofReal (Cg * (N:ℝ)^(-α)) :=
      hGc.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1r (neg_le_neg hαg')) hCg.le))
    -- the real inequality
    have hp1 : 0 ≤ (N:ℝ) * (Cp * (2 * b)^3) := mul_nonneg hNpos.le (mul_nonneg hCp.le (by positivity))
    have hp2 : 0 ≤ Cg * (N:ℝ)^(-α) := mul_nonneg hCg.le hY0
    have hp3 : 0 ≤ CT * ((N:ℝ) * b^2 + (N:ℝ)^(-(1/6 : ℝ))) * T :=
      mul_nonneg (mul_nonneg hCT.le (by positivity)) hT.le
    have hZY : (N:ℝ)^(-(1/6 : ℝ)) ≤ (N:ℝ)^(-α) :=
      Real.rpow_le_rpow_of_exponent_le hN1r (neg_le_neg hα6)
    have hb3 : b^3 ≤ b^2 := by
      have h := mul_le_mul_of_nonneg_left hb1' (by positivity : (0:ℝ) ≤ b^2)
      nlinarith [h]
    have hNb3 : (N:ℝ) * (Cp * (2 * b)^3) ≤ 8 * Cp * ((N:ℝ) * b^2) := by
      have e : (2 * b)^3 = 8 * b^3 := by ring
      rw [e]
      have h := mul_le_mul_of_nonneg_left hb3 (mul_nonneg hNpos.le (mul_nonneg hCp.le (by norm_num : (0:ℝ) ≤ 8)))
      nlinarith [h]
    have hCT' : CT * ((N:ℝ) * b^2 + (N:ℝ)^(-(1/6 : ℝ))) * T ≤ CT * ((N:ℝ) * b^2 + (N:ℝ)^(-α)) * T := by
      apply mul_le_mul_of_nonneg_right _ hT.le
      exact mul_le_mul_of_nonneg_left (by linarith) hCT.le
    have hK' : 8 * Cp + CT * T + Cg ≤ K := by
      rw [hKdef]
      have : 0 ≤ CT * T := mul_nonneg hCT.le hT.le
      have h0 : 0 ≤ (N₃:ℝ)^α := hK0
      nlinarith
    have hXY : 0 ≤ (N:ℝ) * b^2 + (N:ℝ)^(-α) := by linarith
    have hreal : (N:ℝ) * (Cp * (2 * b)^3) + Cg * (N:ℝ)^(-α) +
        CT * ((N:ℝ) * b^2 + (N:ℝ)^(-(1/6 : ℝ))) * T ≤ K * ((N:ℝ) * b^2 + (N:ℝ)^(-α)) := by
      have hA8 : (N:ℝ) * (Cp * (2 * b)^3) + Cg * (N:ℝ)^(-α) +
          CT * ((N:ℝ) * b^2 + (N:ℝ)^(-α)) * T ≤ (8 * Cp + CT * T + Cg) * ((N:ℝ) * b^2 + (N:ℝ)^(-α)) := by
        nlinarith [mul_nonneg hCp.le hY0, mul_nonneg hCg.le hX0, mul_nonneg hCp.le hX0, hNb3]
      have hKm := mul_le_mul_of_nonneg_right hK' hXY
      linarith
    -- total
    calc initialLaw g β ρ N {Z | taggedBad g s i T b Z}
        ≤ initialLaw g β ρ N ((A₁ ∪ Gᶜ) ∪ M₀) := measure_mono hsub
      _ ≤ initialLaw g β ρ N (A₁ ∪ Gᶜ) + initialLaw g β ρ N M₀ := measure_union_le _ _
      _ ≤ (initialLaw g β ρ N A₁ + initialLaw g β ρ N Gᶜ) + initialLaw g β ρ N M₀ :=
          add_le_add (measure_union_le _ _) le_rfl
      _ ≤ ENNReal.ofReal ((N:ℝ) * (Cp * (2 * b)^3)) + ENNReal.ofReal (Cg * (N:ℝ)^(-α)) +
          ENNReal.ofReal (CT * ((N:ℝ) * b^2 + (N:ℝ)^(-(1/6 : ℝ))) * T) :=
          add_le_add (add_le_add hA1 hGcb) hμ
      _ = ENNReal.ofReal ((N:ℝ) * (Cp * (2 * b)^3) + Cg * (N:ℝ)^(-α) +
          CT * ((N:ℝ) * b^2 + (N:ℝ)^(-(1/6 : ℝ))) * T) := by
          rw [ENNReal.ofReal_add (add_nonneg hp1 hp2) hp3, ENNReal.ofReal_add hp1 hp2]
      _ ≤ ENNReal.ofReal (K * ((N:ℝ) * b^2 + (N:ℝ)^(-α))) := ENNReal.ofReal_le_ofReal hreal
