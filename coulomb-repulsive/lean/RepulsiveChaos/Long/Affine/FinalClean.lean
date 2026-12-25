module
public import RepulsiveChaos.Long.GroupDefs
public import RepulsiveChaos.Long.ChordLower
public import RepulsiveChaos.Long.Groups
public import RepulsiveChaos.Long.Affine.PassageAffine
public import RepulsiveChaos.Long.Affine.PassageCost
public import RepulsiveChaos.Long.Affine.Angle
public import RepulsiveChaos.Long.Affine.FinalSum

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.LongFinal
open MeasureTheory Set
open scoped ENNReal
open Classical

/-- (LF3) Regrouping: every centre belongs to exactly one triple `(i,j,e)`. -/
theorem centres_regroup {n : ℕ} (fam : CentreFamily n) (X : Fin fam.count → ℝ≥0∞) :
    ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑' e : ℝ × ℝ,
      (∑ q ∈ Finset.univ.filter (fun q => samePassage (fam.centre q) i j e), X q) ≤ ∑ q, X q := by
  have hA : ∀ i j : Fin n, ∑' e : ℝ × ℝ,
      (∑ q ∈ Finset.univ.filter (fun q => samePassage (fam.centre q) i j e), X q) =
      ∑ q, (if (fam.centre q).anchor = i ∧ (fam.centre q).companion = j then X q else 0) := by
    intro i j
    simp only [Finset.sum_filter]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : (fam.centre q).anchor = i ∧ (fam.centre q).companion = j
    · simp only [samePassage, h, true_and, ite_true]
      simp only [eq_comm, tsum_ite_eq]
    · have h0 : ∀ e : ℝ × ℝ, (if samePassage (fam.centre q) i j e then X q else 0) = 0 := by
        intro e
        rw [ite_eq_right (fun hs => h ⟨hs.1, hs.2.1⟩)]
      rw [ite_eq_right h]
      simp only [h0, tsum_zero]
  have hcount : ∀ q, ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
      (if (fam.centre q).anchor = i ∧ (fam.centre q).companion = j then X q else 0) ≤ X q := by
    intro q
    have hi : ∀ i : Fin n, ∑ j ∈ Finset.Ioi i,
        (if (fam.centre q).anchor = i ∧ (fam.centre q).companion = j then X q else 0) ≤
        (if (fam.centre q).anchor = i then X q else 0) := by
      intro i
      by_cases h : (fam.centre q).anchor = i
      · simp only [h, true_and, ite_true]
        rw [Finset.sum_ite_eq]
        split_ifs <;> simp
      · simp [h]
    calc ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          (if (fam.centre q).anchor = i ∧ (fam.centre q).companion = j then X q else 0)
        ≤ ∑ i : Fin n, (if (fam.centre q).anchor = i then X q else 0) :=
          Finset.sum_le_sum fun i _ => hi i
      _ = X q := by simp
  calc ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑' e : ℝ × ℝ,
        (∑ q ∈ Finset.univ.filter (fun q => samePassage (fam.centre q) i j e), X q)
      = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ q,
          (if (fam.centre q).anchor = i ∧ (fam.centre q).companion = j then X q else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hA i j
    _ = ∑ i : Fin n, ∑ q, ∑ j ∈ Finset.Ioi i,
          (if (fam.centre q).anchor = i ∧ (fam.centre q).companion = j then X q else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ q, ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          (if (fam.centre q).anchor = i ∧ (fam.centre q).companion = j then X q else 0) :=
        Finset.sum_comm
    _ ≤ ∑ q, X q := Finset.sum_le_sum fun q _ => hcount q

/-- (LF4) The clean long passages, for trimmed tests (LF4 route: LF3, passage bounds, LF2, long angle bound). -/
theorem clean_long_budget (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj d) H s rho, (d=1 ∨ d=2) → LongData p a full H s rho →
    ∀ tests : FrameTests d, tests.Valid → (∀ b ∈ tests.frames, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2)) →
    levelBudget p a P H s rho tests (fun i j e => longPassage p a H s i e ∧ cleanLong p a H s i j e) ≤
      ENNReal.ofReal (C*(logScale p.N)^A*(Real.sqrt (ell p H)*(stressJReal p a s)^(3/2:ℝ))) := by
  obtain ⟨c, hc, Nc, hcl⟩ := long_chord_lower D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Caff, Aaff, hCaff, hAaff, Naff, hPA⟩ :=
    passage_affine_bound D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨Npd, hPD⟩ := passage_direction_bound D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨Cla, Ala, hCla, hAla, Nla, hLA⟩ := long_angle_bound_w D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨C2, hC2, N2, hLF2⟩ := affine_cost_total D Delta sigma B hD hDelta hσ hσ' hB
  refine ⟨(1 + Caff) * Cla + Caff * C2, max Ala (Aaff + 2), by positivity, le_max_of_le_left hAla,
    max (max (max (max Nc Naff) Npd) Nla) N2, ?_⟩
  intro n d p a hfix hN full P H s rho hd hLD tests htests hnorm
  have hLD0 := hLD
  unfold LongData at hLD0
  obtain ⟨ha, hfv, hH, hs, hrho, hNTB⟩ := hLD0
  have hN' : ∀ m, m ≤ max (max (max (max Nc Naff) Npd) Nla) N2 → m ≤ p.N := fun m hm => le_trans hm hN
  have hNc : Nc ≤ p.N := hN' _ (by simp)
  have hNaff : Naff ≤ p.N := hN' _ (by simp)
  have hNpd : Npd ≤ p.N := hN' _ (by simp)
  have hNla : Nla ≤ p.N := hN' _ (by simp)
  have hN2' : N2 ≤ p.N := hN' _ (by simp)
  obtain ⟨fam, hfam⟩ := finite_centre_chains p a ha H s rho hH hs hrho
  have hobs : ObservationLower p a H s c fam := by
    intro q
    obtain ⟨hlt, hret, hlp, hcl', ht⟩ := hfam.2.1 q
    exact hcl p a hfix hNc ha full hfv H s rho hH hs hrho hNTB _ _ _ hlt hret hlp hcl' _ ht
  have hH0 : 0 < H := speed_pos hH
  have hL1 : 1 ≤ logScale p.N := one_le_logScale_of ha.valid.1
  have hLpos : 0 < logScale p.N := by linarith
  have hℓ : 0 < ell p H := by
    have hv := ha.valid
    unfold StressParams.Valid at hv
    obtain ⟨-, -, -, -, -, -, -, hlam, -⟩ := hv
    unfold ell
    exact div_pos hlam (pow_pos hH0 2)
  have hJ0 : 0 ≤ stressJReal p a s := by unfold stressJReal; exact ENNReal.toReal_nonneg
  have hκ : 0 ≤ metricKappa p := (frameKappa_le_radius p ha.valid).1.le
  have hIm : ∀ K : GroupKey, MeasurableSet (groupInterior p a H s fam K) :=
    fun K => by unfold groupInterior; exact measurableSet_Icc
  have hUK : ∀ K : GroupKey, 0 < heightUnit K.scale := fun K => by unfold heightUnit; positivity
  have hcostnn : ∀ K : GroupKey, ∀ b ∈ tests.frames, ∀ i,
      0 ≤ groupLabelCost p a P H s fam K b (tests.test b) i := fun K b hb i =>
    groupLabelCost_nonneg p a P H s fam K b (tests.test b) (htests b hb).1 i ha hH0 (hIm K) hκ (hUK K)
  obtain ⟨G, hG⟩ : ∃ G : Fin fam.count → ℝ, ∀ q, G q =
      ∑ b ∈ tests.frames, groupChi p a H s fam (centreKey p a H s (fam.centre q)) b *
        (heightUnit (centreKey p a H s (fam.centre q)).scale *
          (groupLabelCost p a P H s fam (centreKey p a H s (fam.centre q)) b (tests.test b) (fam.centre q).anchor +
           groupLabelCost p a P H s fam (centreKey p a H s (fam.centre q)) b (tests.test b) (fam.centre q).companion)) :=
    ⟨_, fun q => rfl⟩
  have hGnn : ∀ q, 0 ≤ G q := by
    intro q
    rw [hG q]
    refine Finset.sum_nonneg fun b hb => mul_nonneg (groupChi_nonneg_w p a H s fam _ b) ?_
    exact mul_nonneg (hUK _).le (add_nonneg (hcostnn _ b hb _) (hcostnn _ b hb _))
  obtain ⟨W, hW⟩ : ∃ W : Fin fam.count → ℝ, ∀ q, W q =
      (1 + Caff) * angleCost p a H s c (fam.centre q) + Caff * (logScale p.N)^Aaff * G q :=
    ⟨_, fun q => rfl⟩
  have hangnn : ∀ q, 0 ≤ angleCost p a H s c (fam.centre q) := fun q => by
    unfold angleCost
    exact integral_nonneg fun v => integral_nonneg fun w => crossNorm_nonneg_w v w
  have hWnn : ∀ q, 0 ≤ W q := fun q => by
    rw [hW q]
    exact add_nonneg (mul_nonneg (by linarith) (hangnn q))
      (mul_nonneg (mul_nonneg hCaff.le (Real.rpow_nonneg hLpos.le _)) (hGnn q))
  have hWe : ∀ F : Finset (Fin fam.count), ∑ q ∈ F, W q =
      ∑ q ∈ F, angleCost p a H s c (fam.centre q) + Caff * ∑ q ∈ F, angleCost p a H s c (fam.centre q) +
        Caff * (logScale p.N)^Aaff * ∑ q ∈ F, G q := by
    intro F
    rw [show ∑ q ∈ F, W q = ∑ q ∈ F, ((1 + Caff) * angleCost p a H s c (fam.centre q) +
      Caff * (logScale p.N)^Aaff * G q) from Finset.sum_congr rfl fun q _ => hW q,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hreg := centres_regroup fam (fun q => ENNReal.ofReal (W q))
  have hfinal : ell p H * ∑ q, W q ≤ ((1 + Caff) * Cla + Caff * C2) * (logScale p.N)^(max Ala (Aaff + 2)) *
      (Real.sqrt (ell p H) * (stressJReal p a s)^(3/2:ℝ)) := by
    have hWall := hWe Finset.univ
    have hangle := hLA p a hfix hNla ha full hfv H s rho hH hs hrho hNTB fam hfam hobs
    have hG2 := hLF2 p a hfix hN2' full P H s rho hd hLD fam hfam tests htests hnorm
    simp only [← hG] at hG2
    rw [hWall]
    set L := logScale p.N with hLdef
    set J := stressJReal p a s with hJdef
    set ℓ := ell p H with hℓdef
    set A := max Ala (Aaff + 2) with hAdef
    have hX : 0 ≤ Real.sqrt ℓ * J^(3/2:ℝ) := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hJ0 _)
    have hA1 : L^Ala ≤ L^A := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
    have hA2 : L^Aaff * L^(2:ℝ) ≤ L^A := by
      rw [← Real.rpow_add hLpos]; exact Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
    have hL0 : 0 ≤ L^Aaff := Real.rpow_nonneg hLpos.le _
    have hsc : 0 ≤ (1 + Caff) * Cla := by positivity
    have hsc2 : 0 ≤ Caff * C2 := by positivity
    have h1 : (1 + Caff) * Cla * L^Ala ≤ (1 + Caff) * Cla * L^A := mul_le_mul_of_nonneg_left hA1 hsc
    have h2 : Caff * C2 * (L^Aaff * L^(2:ℝ)) ≤ Caff * C2 * L^A := mul_le_mul_of_nonneg_left hA2 hsc2
    have h3 : (1 + Caff) * Cla * L^Ala + Caff * C2 * (L^Aaff * L^(2:ℝ)) ≤ ((1 + Caff) * Cla + Caff * C2) * L^A := by
      calc _ ≤ (1 + Caff) * Cla * L^A + Caff * C2 * L^A := add_le_add h1 h2
        _ = _ := by ring
    calc ℓ * (∑ q, angleCost p a H s c (fam.centre q) + Caff * ∑ q, angleCost p a H s c (fam.centre q) +
          Caff * L^Aaff * ∑ q, G q)
        = (1 + Caff) * (ℓ * ∑ q, angleCost p a H s c (fam.centre q)) +
          Caff * L^Aaff * (ℓ * ∑ q, G q) := by ring
      _ ≤ (1 + Caff) * (Cla * L^Ala * (Real.sqrt ℓ * J^(3/2:ℝ))) +
          Caff * L^Aaff * (C2 * L^(2:ℝ) * (Real.sqrt ℓ * J^(3/2:ℝ))) := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_left _ (by positivity)
            calc _ ≤ Cla * L^Ala * Real.sqrt ℓ * J^(3/2:ℝ) := hangle
              _ = _ := by ring
          · apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCaff.le hL0)
            exact hG2
      _ = ((1 + Caff) * Cla * L^Ala + Caff * C2 * (L^Aaff * L^(2:ℝ))) * (Real.sqrt ℓ * J^(3/2:ℝ)) := by ring
      _ ≤ (((1 + Caff) * Cla + Caff * C2) * L^A) * (Real.sqrt ℓ * J^(3/2:ℝ)) :=
          mul_le_mul_of_nonneg_right (h3) hX
      _ = ((1 + Caff) * Cla + Caff * C2) * L^A * (Real.sqrt ℓ * J^(3/2:ℝ)) := rfl
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ hreg) zero_le) ?_
  · refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => tsum_le_tsum fun e => ?_
    dsimp only
    by_cases h : retainedExcursion a H s rho i j e ∧ (longPassage p a H s i e ∧ cleanLong p a H s i j e)
    · rw [ite_eq_left h]
      have hij : i < j := Finset.mem_Ioi.1 hj
      have hdir := hPD p a hfix hNpd full H s rho hLD fam hfam hobs i j e hij h.1 h.2.1 h.2.2
      have haff := hPA p a hfix hNaff full P H s rho hd hLD fam hfam hobs tests htests hnorm i j e hij
        h.1 h.2.1 h.2.2
      simp only [← hG] at haff
      have hfin : excursionDirection a H i j e + excursionAffine a P H tests i j e ≤
          ∑ q ∈ Finset.univ.filter (fun q => samePassage (fam.centre q) i j e), W q := by
        rw [hWe]
        linarith
      exact le_trans (ENNReal.ofReal_le_ofReal hfin)
        (ENNReal.ofReal_sum_of_nonneg fun q _ => hWnn q).le
    · rw [ite_eq_right h]
      exact zero_le
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => hWnn q), ← ENNReal.ofReal_mul hℓ.le]
    exact ENNReal.ofReal_le_ofReal hfinal


end RepulsiveChaos.LongFinal
