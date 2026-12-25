module

public import ChaosF.Final.Proofs.TrjDefs
public import ChaosF.Final.Proofs.TrjStepBd
public import ChaosF.Final.Proofs.TrjArith
public import ChaosF.Final.Proofs.TrjNum
public import ChaosF.Final.Proofs.TrjBnd
public import ChaosF.Final.Proofs.TrjVis
public import ChaosF.Section4.Proofs.ContactListFinal
public import ChaosF.Section4.Proofs.RegularBlockSlot
public import ChaosF.Section4.Proofs.TestedAnd
public import ChaosF.Section3.WorkBounds

/-! # Part F, `trj_small` (brief item (3), assembly; prefix `trj_`)

`trj_small` gives `TrjSmallStmt` for the constant `C = (8 M C_v + 1)(2T + 1)`, where `C_v` is the visit
constant (`trj_visit_tested`) and `M` the largest list bound. The four `Tested` families are combined
with `tested_and_proof`: the run (`run_exists`, `hrun`), the lists (`inner_lists`, `hlists`), the
regular decomposition (`contact_lists`, giving the exceptional set `Ex`), and the visits at the inner
start times. On each inner step `trj_step_real` bounds the pair count, `trj_step_arith` removes the
polylogarithmic factors, and `trj_sum_final` sums over the `≤ 2T/h + 1` steps. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical

/-- Transfer of a `Tested` statement along an implication of the predicate, at the observation times. -/
theorem tested_mono {N : ℕ} {E : Env} {a : ℝ} {mt : ℕ} {Q Q' : (ℝ → Config N) → ℝ → Prop}
    (h : Tested (N := N) E a mt Q) (himp : ∀ Z te, te ∈ obsMesh E.T N → Q Z te → Q' Z te) :
    Tested (N := N) E a mt Q' := by
  obtain ⟨𝒯, G, hcard, htest, hQ⟩ := h
  exact ⟨𝒯, G, hcard, htest, fun te hte Z hZ hp => himp Z te hte (hQ te hte Z hZ hp)⟩

theorem trj_p_le_pPlus (N : ℕ) : likelihoodScale N ≤ pPlus (scH N) N := by
  have hp0 : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  refine le_mul_of_one_le_right hp0 ?_
  unfold muPlus hc
  have hh : 0 ≤ scH N := by unfold scH powScale; positivity
  have : 0 ≤ scH N / min (scH N) (scD N * scW N ^ (-(2 / 3 : ℝ))) :=
    div_nonneg hh (le_min hh (mul_nonneg (by unfold scD; positivity)
      (Real.rpow_nonneg (by unfold scW powScale; positivity) _)))
  linarith

theorem trj_small (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ζ : ℝ → ℝ) (hζ : Cutoff ζ)
    (T pad Cf cf a : ℝ) (ha : 0 < a)
    (hrun : FrameRunExistsStatement) (hlists : FrameInnerListsStatement) :
    TrjSmallStmt ζ T pad Cf cf a := by
  classical
  by_cases hT : 0 < T
  swap
  · exact ⟨1, one_pos, 0, 0, fun E hE _ hET _ _ _ => absurd (hET ▸ hE.data.T_pos) hT⟩
  obtain ⟨rc, hrc, mtR, NR, hRun⟩ := hrun ζ hζ T pad Cf cf (a + 2) (by linarith)
  obtain ⟨Cl, hCl, ml, m₁l, mtL, NL, hLists⟩ :=
    hlists χ hχ T pad Cf cf (a + 2) (by linarith) rc hrc
  obtain ⟨Cc, hCc, mc, m₁c, mtC, NC, hContact⟩ :=
    contact_lists_proof T pad Cf cf (a + 2) (by linarith) rc hrc Work.signed_scalar_unif
  obtain ⟨Cv, hCv, NV, hVis⟩ := trj_visit_tested T pad Cf cf (a + 2) (by linarith) hT
  obtain ⟨NP, hNP⟩ := partition_lengths_proof T hT
  obtain ⟨K0, hK0def⟩ : ∃ K0 : ℝ, K0 = max 1 (max Cl Cc) := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = max m₁l m₁c := ⟨_, rfl⟩
  obtain ⟨Mx, hMxdef⟩ : ∃ Mx : ℕ, Mx = ml + mc := ⟨_, rfl⟩
  obtain ⟨K3, hK3def⟩ : ∃ K3 : ℝ, K3 = 2 * (M : ℝ) * Cv + 4 * rc.CR * K0 ^ 2 + K0 ^ 2 + 2 * (M : ℝ) * K0 ^ 2 :=
    ⟨_, rfl⟩
  have hK0 : 1 ≤ K0 := by rw [hK0def]; exact le_max_left _ _
  have hK0C : Cl ≤ K0 := by rw [hK0def]; exact (le_max_left Cl Cc).trans (le_max_right _ _)
  have hK0C' : Cc ≤ K0 := by rw [hK0def]; exact (le_max_right Cl Cc).trans (le_max_right _ _)
  have hCR0 : 0 ≤ rc.CR := le_trans zero_le_one hrc.1
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hK3 : 0 ≤ K3 := by
    rw [hK3def]
    have h1 : 0 ≤ (M : ℝ) * Cv := mul_nonneg hM0 hCv.le
    have h2 : 0 ≤ rc.CR * K0 ^ 2 := mul_nonneg hCR0 (sq_nonneg _)
    have h3 : 0 ≤ (M : ℝ) * K0 ^ 2 := mul_nonneg hM0 (sq_nonneg _)
    nlinarith [sq_nonneg K0]
  obtain ⟨NN, hNN⟩ := trj_numerics' K3 hK3 (Mx * 2)
  obtain ⟨NS, hNS⟩ := Filter.eventually_atTop.1
    ((trj_rpow_dom (-(1 / 2 : ℝ)) ((-260880 : ℝ) * eta) 4 (by unfold eta; norm_num)).and
      ((trj_rpow_dom (-(1 / 2 : ℝ)) ((-370559 : ℝ) * eta) 2 (by unfold eta; norm_num)).and
        (trj_hdelta Cl hCl.le ml)))
  refine ⟨(8 * (M : ℝ) * Cv + 1) * (2 * T + 1), ?_, max (max mtR mtL + 1) (max mtC 2 + 1) + 1,
    max (max (max NR NL) (max NC NV)) (max (max NP NN) NS), fun E hE hζE hET N hN hN2 => ?_⟩
  · have h1 : 0 ≤ 8 * (M : ℝ) * Cv := mul_nonneg (mul_nonneg (by norm_num) hM0) hCv.le
    exact mul_pos (by linarith) (by linarith)
  have hNR : NR ≤ N := by omega
  have hNL : NL ≤ N := by omega
  have hNC : NC ≤ N := by omega
  have hNV : NV ≤ N := by omega
  have hNP' : NP ≤ N := by omega
  have hNN' : NN ≤ N := by omega
  have hNS' : NS ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hx0 : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith [Real.exp_one_lt_d9]
  have hL0 : 0 ≤ logScale N := by linarith
  have hp1 : 1 ≤ likelihoodScale N :=
    Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num [eta])
  have hp0 : 0 ≤ likelihoodScale N := by linarith
  have hpq : likelihoodScale N ≤ pPlus (scH N) N := trj_p_le_pPlus N
  obtain ⟨-, -, -, hBig, -, hlenT, -, hbo, hoi⟩ := hNP N (by omega)
  have hlpos : 0 < innerLen T N :=
    (by unfold scH powScale; positivity : 0 < scH N / 2).trans_le hlenT.1
  have hBlen : 0 < blockLen T N :=
    (by unfold scBigH powScale; positivity : 0 < scBigH N / 2).trans_le hBig.1
  have hparts : blockLen T N = (↑(nOuter T N * nInner T N) : ℝ) * innerLen T N := by
    rw [hbo, hoi]; push_cast; ring
  have hh0 : 0 < scH N := by unfold scH powScale; positivity
  have hh1 : scH N ≤ 1 := by
    rw [trj_scH_eq]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by unfold eta; norm_num)
  have hε0 : 0 ≤ E.ε N := by unfold Env.ε coreRadius; positivity
  have hεpos : 0 < E.ε N := by unfold Env.ε coreRadius; positivity
  have hAB := tested_and_proof hN2 (a := a + 1) (a' := a + 2) (by linarith)
    (hRun E hE hζE hET N hNR hN2) (hLists E hE hET N hNL hN2) hp1
  have hCD := tested_and_proof hN2 (a := a + 1) (a' := a + 2) (by linarith)
    (hContact E hE hET N hNC hN2) (hVis E hE hET N hNV hN2) hp1
  have hAll := tested_and_proof hN2 (a := a) (a' := a + 1) (le_refl _) hAB hCD hp1
  refine tested_mono hAll ?_
  rintro Z te hte ⟨⟨⟨R, hR⟩, hLs⟩, hCt, hVs⟩
  obtain ⟨k, hk⟩ := hte
  have hte0 : 0 ≤ te := by
    rw [hk]; exact le_min (by rw [hET]; exact hT.le) (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hx0.le _))
  have hteT : te ≤ T := by
    have h1 : te ≤ E.T := by rw [hk]; exact min_le_left _ _
    rw [hET] at h1
    exact h1
  intro r hr1 hr2
  have hr0 : 0 ≤ r := le_trans hε0 hr1
  -- the scales: `2 r ≤ scH N` and `r ≤ scd N`
  have hS1 : 4 * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ scH N := by
    rw [trj_scH_eq]; exact (hNS N hNS').1
  have hS2 : 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ scd N := by
    rw [trj_scd_eq]; exact (hNS N hNS').2.1
  have hdr : r ≤ scd N := le_trans hr2 hS2
  have h2r : 2 * r ≤ scH N := by linarith [hr2, hS1]
  obtain ⟨α, hα1, hα2⟩ := trj_dyadic hεpos hr1
  have hαs : E.ε N * 2 ^ α ≤ scH N := by linarith
  -- the number of inner steps
  have hn : (nSteps (innerLen T N) te : ℝ) ≤ 2 * T / scH N + 1 := by
    have h1 : (nSteps (innerLen T N) te : ℝ) < te / innerLen T N + 1 := by
      unfold nSteps
      exact Nat.ceil_lt_add_one (div_nonneg hte0 hlpos.le)
    have h2 : te / innerLen T N ≤ T / innerLen T N := by gcongr
    have h3 : T / innerLen T N ≤ 2 * T / scH N := by
      rw [div_le_div_iff₀ hlpos hh0]
      nlinarith [hlenT.1, hT.le]
    linarith
  -- the sum over the inner steps
  have hper : ∀ j ∈ Finset.range (nSteps (innerLen T N) te),
      (trjPairCount Z (startOf (innerLen T N) j) (endOf (innerLen T N) te j) r : ℝ) ≤
        8 * (M : ℝ) * Cv * ((N : ℝ) ^ 2 * scH N * r ^ 2) +
          K3 * (logScale N ^ Mx) ^ 2 * (likelihoodScale N * pPlus (scH N) N) := by
    intro j hj
    have hjn : j < nSteps (innerLen T N) te := Finset.mem_range.1 hj
    obtain ⟨S₀, S, hL⟩ := hLs R hR j hjn
    obtain ⟨-, ⟨Ex, hExc, hEx⟩, htouch, -⟩ := hCt R hR j hjn
    obtain ⟨hl, -⟩ := regular_block_slot E.T N te j (by rwa [hET]) (by rwa [hET]) (by rwa [hET])
      (by rwa [hET])
    obtain ⟨hReady, -, hUcard, -, -⟩ := hR _ hl
    have hJc : ((R.inner E Z te j).J.card : ℝ) ≤ rc.CR * likelihoodScale N :=
      hUcard.trans hReady.k_up
    have e1 : (R.inner E Z te j).a = startOf (innerLen T N) j := by rw [← hET]; rfl
    have e2 : (R.inner E Z te j).b = endOf (innerLen T N) te j := by rw [← hET]; rfl
    have hdI : (R.inner E Z te j).d = scd N := rfl
    have hhI : (R.inner E Z te j).h = scH N := rfl
    obtain ⟨O, hO, hOP⟩ := hVs j hjn α hαs
    rw [← e1, ← e2] at hOP
    have hPq : (R.inner E Z te j).P ≤ likelihoodScale N + (Cc * logScale N ^ mc) * pPlus (scH N) N := by
      have hP : (R.inner E Z te j).P =
          likelihoodScale N + (((R.inner E Z te j).touched Z).card : ℝ) := rfl
      rw [hP]
      linarith [htouch]
    have hΛl : 0 ≤ Cl * logScale N ^ ml := mul_nonneg hCl.le (pow_nonneg hL0 _)
    have hΛc : 0 ≤ Cc * logScale N ^ mc := mul_nonneg hCc.le (pow_nonneg hL0 _)
    have hδ : Cl * logScale N ^ ml * powScale (-20700) N ≤ 1 / 2 := (hNS N hNS').2.2
    have hstep := trj_step_real E χ (R.inner E Z te j) Z (Cl * logScale N ^ ml) (Cc * logScale N ^ mc)
      m₁l m₁c M S₀ S Ex rc.CR (likelihoodScale N) (pPlus (scH N) N) Cv r α hL
      (fun i hi hn => (hEx i hi hn).1) hExc hJc hPq hΛl hΛc hCR0 hCv.le hp0 hε0
      (by rw [hhI]; exact hh0.le) hδ hr1 hα1 hα2 (by rw [hdI]; exact hdr) ⟨O, hO, hOP⟩
      (by rw [hMdef]; exact le_max_left _ _) (by rw [hMdef]; exact le_max_right _ _)
    rw [hhI, e1, e2] at hstep
    have hWge : 1 ≤ logScale N ^ Mx := one_le_pow₀ hL1
    have hΛl' : Cl * logScale N ^ ml ≤ K0 * logScale N ^ Mx :=
      mul_le_mul hK0C (pow_le_pow_right₀ hL1 (by omega)) (pow_nonneg hL0 _) (by linarith)
    have hΛc' : Cc * logScale N ^ mc ≤ K0 * logScale N ^ Mx :=
      mul_le_mul hK0C' (pow_le_pow_right₀ hL1 (by omega)) (pow_nonneg hL0 _) (by linarith)
    have harith := trj_step_arith (likelihoodScale N) (pPlus (scH N) N) (Cl * logScale N ^ ml)
      (Cc * logScale N ^ mc) (logScale N ^ Mx) K0 M Cv rc.CR ((N : ℝ) ^ 2 * scH N * r ^ 2)
      hp1 hpq hWge hK0 hΛl hΛl' hΛc hΛc' hM0 hCv.le hCR0
      (mul_nonneg (mul_nonneg (sq_nonneg _) hh0.le) (sq_nonneg _))
    rw [← hK3def] at harith
    have hcount : (trjPairCount Z (startOf (innerLen T N) j) (endOf (innerLen T N) te j) r : ℝ) ≤
        8 * (M : ℝ) * Cv * ((N : ℝ) ^ 2 * scH N * r ^ 2) +
          K3 * (logScale N ^ Mx) ^ 2 * (likelihoodScale N * pPlus (scH N) N) := by
      linarith [hstep, harith]
    exact hcount
  have hsum := Finset.sum_le_sum hper
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hW2 : (logScale N ^ Mx) ^ 2 = logScale N ^ (Mx * 2) := (pow_mul _ _ _).symm
  have hnum : K3 * (logScale N ^ Mx) ^ 2 * (likelihoodScale N * (pPlus (scH N) N / scH N)) ≤
      (N : ℝ) ^ 2 * (E.ε N) ^ 2 := by
    rw [hW2]
    exact hNN E.β hE.beta N hNN' hN2
  have hsf := trj_sum_final (nSteps (innerLen T N) te : ℝ) T (scH N) ((N : ℝ) ^ 2) r (E.ε N)
    (8 * (M : ℝ) * Cv) (K3 * (logScale N ^ Mx) ^ 2) (likelihoodScale N) (pPlus (scH N) N)
    hn (Nat.cast_nonneg _) hT.le hh0 hh1 (by positivity) hr0 hr1 hε0
    (mul_nonneg (mul_nonneg (by norm_num) hM0) hCv.le) (mul_nonneg hK3 (sq_nonneg _)) hp0
    (le_trans hp0 hpq) hnum
  linarith [hsum, hsf]

end ChaosF.Proofs
