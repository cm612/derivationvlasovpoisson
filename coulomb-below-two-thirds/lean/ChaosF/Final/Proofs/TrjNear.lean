module

public import ChaosF.Final.Proofs.TrjNearB2
public import ChaosF.Final.Proofs.TrjNearC
public import ChaosF.Final.Proofs.TrjNearD
public import ChaosF.Final.Proofs.TrjSmall

/-! # Part F, `trj_near`: the near force of the trajectories (prefix `trn_`, final theorem `trj_near`)

N2' `trn_step_pairs2` (one inner step, `TrjNearB2`), N3 `trn_far_all` (`TrjNearC`), N4 `trn_numerics`
(`TrjNearD`), N5 `trn_time_sum` (the time integral as a sum over the inner steps, here), and the assembly
`trj_near` with the `Tested` families `hrun`, `contact_lists_proof`, `trn_far_all` and `hsmall`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset
open ChaosF

/-- `TrjNearStmt` with the additional hypothesis `E.ζ = ζ`, as in `TrjSmallStmt`. -/
def TrjNearStmtZ (ζ : ℝ → ℝ) (T pad Cf cf a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    Tested (N := N) E a mt fun Z te =>
      ∫ u in (0 : ℝ)..te, ∑ i : Fin N, ∑ j ∈ (univ.erase i).filter (fun j => ‖(Z u i).1 - (Z u j).1‖ < (N : ℝ) ^ (-(31 / 50 : ℝ))),
        charge N * ‖E.K N ((Z u i).1 - (Z u j).1)‖ ≤ C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))

/-- The inner steps `[startOf l j, endOf l te j]` of `[0, te]`: they lie in `[0, te]`, are ordered, and
have length at most `l`. -/
theorem trn_step_ab (l te : ℝ) (hl : 0 < l) (j : ℕ) (hj : j < nSteps l te) :
    0 ≤ startOf l j ∧ startOf l j ≤ endOf l te j ∧ endOf l te j ≤ te ∧ endOf l te j - startOf l j ≤ l := by
  have hj' : j < ⌈te / l⌉₊ := hj
  have h1 : (j : ℝ) < te / l := Nat.lt_ceil.1 hj'
  have h2 : (j : ℝ) * l < te := (lt_div_iff₀ hl).1 h1
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  unfold startOf endOf
  refine ⟨mul_nonneg h0 hl.le, le_min ?_ h2.le, min_le_right _ _, ?_⟩
  · nlinarith
  · linarith [min_le_left (((j : ℝ) + 1) * l) te]

/-- N5: the time integral over `[0, te]` as the sum over the inner steps `[startOf l j, endOf l te j]`. -/
theorem trn_time_sum (l te : ℝ) (f : ℝ → ℝ) (hl : 0 < l) (hte : 0 ≤ te) (hf : IntervalIntegrable f volume 0 te) :
    ∫ u in (0 : ℝ)..te, f u = ∑ j ∈ Finset.range (nSteps l te), ∫ u in startOf l j..endOf l te j, f u := by
  have hnl : te ≤ (nSteps l te : ℝ) * l := by
    have h1 : te / l ≤ (nSteps l te : ℝ) := Nat.le_ceil (te / l)
    rwa [div_le_iff₀ hl] at h1
  have key := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
    (a := fun k : ℕ => min ((k : ℝ) * l) te) (n := nSteps l te) (fun k hk => by
      obtain ⟨h0, -, h2, -⟩ := trn_step_ab l te hl k hk
      apply hf.mono_set
      apply Set.uIcc_subset_uIcc
      · exact Set.mem_uIcc.2 (Or.inl ⟨le_min (mul_nonneg (Nat.cast_nonneg _) hl.le) hte, min_le_right _ _⟩)
      · exact Set.mem_uIcc.2 (Or.inl ⟨le_min (mul_nonneg (Nat.cast_nonneg _) hl.le) hte, min_le_right _ _⟩))
  have h0' : min (((0 : ℕ) : ℝ) * l) te = 0 := by rw [Nat.cast_zero, zero_mul, min_eq_left hte]
  have hn' : min (((nSteps l te : ℕ) : ℝ) * l) te = te := min_eq_right hnl
  simp only [h0', hn'] at key
  rw [← key]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨-, h1, h2, -⟩ := trn_step_ab l te hl k (Finset.mem_range.1 hk)
  have hs : min ((k : ℝ) * l) te = startOf l k := by
    unfold startOf; exact min_eq_left (h1.trans h2) 
  have he : min (((k + 1 : ℕ) : ℝ) * l) te = endOf l te k := by
    unfold endOf; push_cast; rfl
  rw [hs, he]

theorem trn_eps_le (N : ℕ) (hN : 1 ≤ N) (β : ℝ) (hβ : 7 / 10 ≤ β) :
    coreRadius β N ≤ (N : ℝ) ^ (-(31 / 50 : ℝ)) := by
  unfold coreRadius
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)

theorem trn_rc_le_half (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h : (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  linarith

theorem trn_rc_le_scd (N : ℕ) (hN : 1 ≤ N) : (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ scd N := by
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [trj_scd_eq]
  exact Real.rpow_le_rpow_of_exponent_le hx1 (by unfold eta; norm_num)

theorem trn_eps_le_scd (N : ℕ) (hN : 1 ≤ N) (β : ℝ) (hβ : 7 / 10 ≤ β) : coreRadius β N ≤ scd N :=
  (trn_eps_le N hN β hβ).trans (trn_rc_le_scd N hN)

/-- The list-size constant of the inner steps: `Λ(1+Λ)p₊` bounds `|Sᶜ|`, and `⌈·⌉+1` is a natural number. -/
theorem trn_K0_bound (Cc A P : ℝ) (hCc : 0 ≤ Cc) (hA : 1 ≤ A) (hP : 1 ≤ P) :
    Cc * A * (1 + Cc * A) * P + 2 ≤ (Cc * (1 + Cc) + 2) * (A ^ 2) * P := by
  have hA0 : 0 ≤ A := by linarith
  have hP0 : 0 ≤ P := by linarith
  have h1 : 0 ≤ Cc * A * P * (A - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCc hA0) hP0) (by linarith)
  have h2 : 1 ≤ A ^ 2 * P := by nlinarith
  nlinarith

/-- Final theorem `trj_near` (the near force of the trajectories), assembled from N2' to N5. -/
theorem trj_near (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf a : ℝ) (ha : 0 < a)
    (hsmall : ∀ a' > 0, TrjSmallStmt ζ T pad Cf cf a')
    (hrun : FrameRunExistsStatement) : TrjNearStmtZ ζ T pad Cf cf a := by
  classical
  by_cases hT : 0 < T
  swap
  · exact ⟨1, one_pos, 0, 0, fun E hE _ hET _ _ _ => absurd (hET ▸ hE.data.T_pos) hT⟩
  obtain ⟨Cs, hCs, hpairs⟩ := trn_step_pairs2
  obtain ⟨Cfar, hCfar, mtF, NF, hFar⟩ := trn_far_all T pad Cf cf (a + 2) (by linarith)
  obtain ⟨rc, hrc, mtR, NR, hRun⟩ := hrun ζ hζ T pad Cf cf (a + 2) (by linarith)
  obtain ⟨Cc, hCc, mc, m₁c, mtC, NC, hContact⟩ :=
    contact_lists_proof T pad Cf cf (a + 2) (by linarith) rc hrc Work.signed_scalar_unif
  obtain ⟨Cs0, hCs0, mtS, NS, hSmall⟩ := hsmall (a + 2) (by linarith)
  obtain ⟨NP, hNP⟩ := partition_lengths_proof T hT
  obtain ⟨Cn, hCn, NNum, hNum⟩ := trn_numerics T (Cc * (1 + Cc) + 2) Cs0 Cfar (2 * mc) (m₁c + 1)
    hT.le (by nlinarith [hCc]) hCfar.le
  refine ⟨2 * Cs * Cn, mul_pos (mul_pos two_pos hCs) hCn, max (max mtR mtC + 1) (max mtF mtS + 1) + 1,
    max (max NR NC) (max (max NF NS) (max NNum NP)), fun E hE hζE hET N hN hN2 => ?_⟩
  have hNR : NR ≤ N := by omega
  have hNC : NC ≤ N := by omega
  have hNF : NF ≤ N := by omega
  have hNS : NS ≤ N := by omega
  have hNN : NNum ≤ N := by omega
  have hNP' : NP ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hx0 : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith [Real.exp_one_lt_d9]
  have hL0 : 0 ≤ logScale N := by linarith
  have hp1 : 1 ≤ likelihoodScale N := Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num [eta])
  have hpq : likelihoodScale N ≤ pPlus (scH N) N := trj_p_le_pPlus N
  obtain ⟨-, -, -, hBig, -, hlenT, -, hbo, hoi⟩ := hNP N (by omega)
  have hlpos : 0 < innerLen T N :=
    (by unfold scH powScale; positivity : 0 < scH N / 2).trans_le hlenT.1
  have hh0 : 0 < scH N := by unfold scH powScale; positivity
  have hh1 : scH N ≤ 1 := by
    rw [trj_scH_eq]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by unfold eta; norm_num)
  have hεpos : 0 < E.ε N := by unfold Env.ε coreRadius; positivity
  obtain ⟨hβ1, hβ2⟩ := hE.beta
  have hεdef : E.ε N = coreRadius E.β N := rfl
  have hKeq : ∀ x : Pos, E.K N x = coreForce ζ (E.ε N) x := fun x => by
    unfold Env.K; rw [hζE]
  -- the families, combined by `tested_and_proof`
  have hAB := tested_and_proof hN2 (a := a + 1) (a' := a + 2) (by linarith)
    (hRun E hE hζE hET N hNR hN2) (hContact E hE hET N hNC hN2) hp1
  have hCD := tested_and_proof hN2 (a := a + 1) (a' := a + 2) (by linarith)
    (hFar E hE hET N hNF hN2) (hSmall E hE hζE hET N hNS hN2) hp1
  have hAll := tested_and_proof hN2 (a := a) (a' := a + 1) (le_refl _) hAB hCD hp1
  obtain ⟨𝒯, G, hcard, htest, hQ⟩ := hAll
  refine ⟨𝒯, G, hcard, htest, fun te hte Z hZs hG => ?_⟩
  obtain ⟨⟨⟨R, hR⟩, hCt⟩, hFl, hSm⟩ := hQ te hte Z hZs hG
  obtain ⟨k, hk⟩ := hte
  have hte0 : 0 ≤ te := by
    rw [hk]; exact le_min (by rw [hET]; exact hT.le) (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hx0.le _))
  have hteT : te ≤ T := by
    have h1 : te ≤ E.T := by rw [hk]; exact min_le_left _ _
    rw [hET] at h1
    exact h1
  have hZ : ∀ t, HasDerivAt Z (CoulombCutoff.particleField (coreForce ζ (E.ε N)) (Z t)) t := by
    intro t; rw [← hζE]; exact hZs.2 t
  have hdist : ∀ t, ∀ i j : Fin N, i ≠ j → (Z t i).1 ≠ (Z t j).1 := fun t => hZs.1 t
  -- the list constants: `Λ = C_c L^{m_c}`, `K₀ ≥ Λ(1+Λ)p₊`, `m = m₁ + 1`
  obtain ⟨K₀, hK₀def⟩ : ∃ K₀ : ℕ, K₀ = ⌈Cc * logScale N ^ mc * (1 + Cc * logScale N ^ mc) * pPlus (scH N) N⌉₊ + 1 :=
    ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Cc * logScale N ^ mc := mul_nonneg hCc.le (pow_nonneg hL0 _)
  have hK₀x : Cc * logScale N ^ mc * (1 + Cc * logScale N ^ mc) * pPlus (scH N) N ≤ (K₀ : ℝ) := by
    rw [hK₀def]; push_cast
    linarith [Nat.le_ceil (Cc * logScale N ^ mc * (1 + Cc * logScale N ^ mc) * pPlus (scH N) N)]
  have hK₀1 : 1 ≤ K₀ := by rw [hK₀def]; omega
  have hKc : (K₀ : ℝ) ≤ (Cc * (1 + Cc) + 2) * logScale N ^ (2 * mc) * pPlus (scH N) N := by
    have hA : 1 ≤ logScale N ^ mc := one_le_pow₀ hL1
    have hP : 1 ≤ pPlus (scH N) N := le_trans hp1 hpq
    have key := trn_K0_bound Cc (logScale N ^ mc) (pPlus (scH N) N) hCc.le hA hP
    have hA2 : (logScale N ^ mc) ^ 2 = logScale N ^ (2 * mc) := by rw [← pow_mul, mul_comm]
    rw [hA2] at key
    have hx : (K₀ : ℝ) < Cc * logScale N ^ mc * (1 + Cc * logScale N ^ mc) * pPlus (scH N) N + 2 := by
      rw [hK₀def]; push_cast
      linarith [Nat.ceil_lt_add_one (show 0 ≤ Cc * logScale N ^ mc * (1 + Cc * logScale N ^ mc) * pPlus (scH N) N from
        mul_nonneg (mul_nonneg hΛ0 (by linarith)) (by linarith))]
    linarith
  -- the number of inner steps and the small pair counts at `r_c = N^{-31/50}`
  have hn : (nSteps (innerLen T N) te : ℝ) ≤ 2 * T / scH N + 1 := by
    have h1 : (nSteps (innerLen T N) te : ℝ) < te / innerLen T N + 1 := by
      unfold nSteps
      exact Nat.ceil_lt_add_one (div_nonneg hte0 hlpos.le)
    have h2 : te / innerLen T N ≤ T / innerLen T N := by gcongr
    have h3 : T / innerLen T N ≤ 2 * T / scH N := by
      rw [div_le_div_iff₀ hlpos hh0]
      nlinarith [hlenT.1, hT.le]
    linarith
  have hHle : innerLen T N ≤ scH N := hlenT.2
  have hεr : E.ε N ≤ (N : ℝ) ^ (-(31 / 50 : ℝ)) := trn_eps_le N hN1 E.β hβ1
  have hPsum := hSm ((N : ℝ) ^ (-(31 / 50 : ℝ))) hεr (trn_rc_le_half N hN1)
  have hP0 : 0 ≤ ∑ j ∈ Finset.range (nSteps (innerLen T N) te),
      (trjPairCount Z (startOf (innerLen T N) j) (endOf (innerLen T N) te j) ((N : ℝ) ^ (-(31 / 50 : ℝ))) : ℝ) :=
    Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have hnum := hNum E.β hβ1 hβ2 N hNN hN2 (nSteps (innerLen T N) te) K₀ _ (innerLen T N) hn hKc hP0 hPsum
    hlpos.le hHle
  rw [← hεdef] at hnum
  -- the bound on one inner step
  have hstep : ∀ j ∈ Finset.range (nSteps (innerLen T N) te),
      ∫ u in startOf (innerLen T N) j..endOf (innerLen T N) te j,
        (∑ i : Fin N, ∑ j' ∈ (univ.erase i).filter (fun j' => ‖(Z u i).1 - (Z u j').1‖ < (N : ℝ) ^ (-(31 / 50 : ℝ))),
          charge N * ‖coreForce ζ (E.ε N) ((Z u i).1 - (Z u j').1)‖) ≤
      2 * (Cs * ((K₀ : ℝ) ^ 3 * Real.sqrt (charge N / E.ε N) + (K₀ : ℝ) ^ 2 * Cfar * innerLen T N)) +
        (trjPairCount Z (startOf (innerLen T N) j) (endOf (innerLen T N) te j) ((N : ℝ) ^ (-(31 / 50 : ℝ))) : ℝ) *
          (2 * (Cs * (((m₁c + 1 : ℕ) : ℝ) ^ 3 * Real.sqrt (charge N / E.ε N) +
            ((m₁c + 1 : ℕ) : ℝ) ^ 2 * Cfar * innerLen T N))) := by
    intro j hj
    have hjn : j < nSteps (innerLen T N) te := Finset.mem_range.1 hj
    obtain ⟨hA0, hAB', hBte, hLj⟩ := trn_step_ab (innerLen T N) te hlpos j hjn
    obtain ⟨-, -, htouch, S, hS⟩ := hCt R hR j hjn
    have e1 : (R.inner E Z te j).a = startOf (innerLen T N) j := by rw [← hET]; rfl
    have e2 : (R.inner E Z te j).b = endOf (innerLen T N) te j := by rw [← hET]; rfl
    have hdI : (R.inner E Z te j).d = scd N := rfl
    have hab : (R.inner E Z te j).a ≤ (R.inner E Z te j).b := by rw [e1, e2]; exact hAB'
    have hL := hS.list
    have hKS : ((Sᶜ).card : ℝ) ≤ K₀ := by
      have h1 := hL.missing
      have hPI : (R.inner E Z te j).P = likelihoodScale N + ((R.inner E Z te j).touched Z).card := rfl
      have h2 : Cc * logScale N ^ mc * ((R.inner E Z te j).P) ≤
          Cc * logScale N ^ mc * (pPlus (scH N) N + Cc * logScale N ^ mc * pPlus (scH N) N) := by
        apply mul_le_mul_of_nonneg_left _ hΛ0
        rw [hPI]; linarith [htouch, hpq]
      have h3 : Cc * logScale N ^ mc * (pPlus (scH N) N + Cc * logScale N ^ mc * pPlus (scH N) N) =
          Cc * logScale N ^ mc * (1 + Cc * logScale N ^ mc) * pPlus (scH N) N := by ring
      linarith [hK₀x]
    have hKm : (m₁c : ℝ) ≤ ((m₁c + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hrd : (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ (R.inner E Z te j).d := by
      rw [hdI]; exact trn_rc_le_scd N hN1
    have hεd : E.ε N ≤ (R.inner E Z te j).d := by
      rw [hdI]; exact trn_eps_le_scd N hN1 E.β hβ1
    have hfarI : ∀ u ∈ Icc (R.inner E Z te j).a (R.inner E Z te j).b, ∀ l : Fin N,
        ∑ j' ∈ univ.erase l, charge N / max (R.inner E Z te j).d ‖(Z u l).1 - (Z u j').1‖ ^ 2 ≤ Cfar := by
      intro u hu l
      rw [e1, e2] at hu
      rw [hdI]
      exact hFl u ⟨le_trans hA0 hu.1, le_trans hu.2 hBte⟩ l
    have hpair := hpairs ζ hζ (E.ε N) hεpos N hN1 Z hZ hdist (R.inner E Z te j) hab S
      (Cc * logScale N ^ mc) m₁c hL ((N : ℝ) ^ (-(31 / 50 : ℝ))) hrd hεd Cfar hCfar.le hfarI K₀ (m₁c + 1)
      hK₀1 (by omega) hKS hKm
    rw [e1, e2] at hpair
    have hK2 : 0 ≤ (K₀ : ℝ) ^ 2 * Cfar := mul_nonneg (sq_nonneg _) hCfar.le
    have hm2 : 0 ≤ ((m₁c + 1 : ℕ) : ℝ) ^ 2 * Cfar := mul_nonneg (sq_nonneg _) hCfar.le
    have hQ0 : (0 : ℝ) ≤ (trjPairCount Z (startOf (innerLen T N) j) (endOf (innerLen T N) te j) ((N : ℝ) ^ (-(31 / 50 : ℝ))) : ℝ) :=
      Nat.cast_nonneg _
    have ha1 : Cs * ((K₀ : ℝ) ^ 3 * Real.sqrt (charge N / E.ε N) + (K₀ : ℝ) ^ 2 * Cfar * (endOf (innerLen T N) te j - startOf (innerLen T N) j)) ≤
        Cs * ((K₀ : ℝ) ^ 3 * Real.sqrt (charge N / E.ε N) + (K₀ : ℝ) ^ 2 * Cfar * innerLen T N) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hLj hK2]) hCs.le
    have ha2 : Cs * (((m₁c + 1 : ℕ) : ℝ) ^ 3 * Real.sqrt (charge N / E.ε N) +
        ((m₁c + 1 : ℕ) : ℝ) ^ 2 * Cfar * (endOf (innerLen T N) te j - startOf (innerLen T N) j)) ≤
        Cs * (((m₁c + 1 : ℕ) : ℝ) ^ 3 * Real.sqrt (charge N / E.ε N) +
          ((m₁c + 1 : ℕ) : ℝ) ^ 2 * Cfar * innerLen T N) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hLj hm2]) hCs.le
    linarith [hpair, ha1, ha2, mul_le_mul_of_nonneg_left ha2 hQ0]
  -- the sum over the steps
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = ∑ j ∈ Finset.range (nSteps (innerLen T N) te),
      (trjPairCount Z (startOf (innerLen T N) j) (endOf (innerLen T N) te j) ((N : ℝ) ^ (-(31 / 50 : ℝ))) : ℝ) :=
    ⟨_, rfl⟩
  rw [← hPdef] at hPsum hP0 hnum
  simp only [hKeq]
  have hR0 : 0 ≤ 2 * Cs * Cn * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hCs.le) hCn.le) hx0.le)
      (Real.rpow_nonneg hx0.le _)
  by_cases hfi : IntervalIntegrable (fun u => ∑ i : Fin N, ∑ j' ∈ (univ.erase i).filter
      (fun j' => ‖(Z u i).1 - (Z u j').1‖ < (N : ℝ) ^ (-(31 / 50 : ℝ))),
      charge N * ‖coreForce ζ (E.ε N) ((Z u i).1 - (Z u j').1)‖) volume 0 te
  swap
  · rw [intervalIntegral.integral_undef hfi]; exact hR0
  rw [trn_time_sum (innerLen T N) te _ hlpos hte0 hfi]
  have hsum := Finset.sum_le_sum hstep
  have hnum' : (nSteps (innerLen T N) te : ℝ) * ((K₀ : ℝ) ^ 3 * Real.sqrt (charge N / E.ε N) + (K₀ : ℝ) ^ 2 * Cfar * innerLen T N) +
      P * (((m₁c + 1 : ℕ) : ℝ) ^ 3 * Real.sqrt (charge N / E.ε N) + ((m₁c + 1 : ℕ) : ℝ) ^ 2 * Cfar * innerLen T N) ≤
      Cn * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    linarith [hnum]
  calc ∑ j ∈ Finset.range (nSteps (innerLen T N) te), ∫ u in startOf (innerLen T N) j..endOf (innerLen T N) te j,
        (∑ i : Fin N, ∑ j' ∈ (univ.erase i).filter (fun j' => ‖(Z u i).1 - (Z u j').1‖ < (N : ℝ) ^ (-(31 / 50 : ℝ))),
          charge N * ‖coreForce ζ (E.ε N) ((Z u i).1 - (Z u j').1)‖)
      ≤ ∑ j ∈ Finset.range (nSteps (innerLen T N) te), (2 * (Cs * ((K₀ : ℝ) ^ 3 * Real.sqrt (charge N / E.ε N) + (K₀ : ℝ) ^ 2 * Cfar * innerLen T N)) +
        (trjPairCount Z (startOf (innerLen T N) j) (endOf (innerLen T N) te j) ((N : ℝ) ^ (-(31 / 50 : ℝ))) : ℝ) *
          (2 * (Cs * (((m₁c + 1 : ℕ) : ℝ) ^ 3 * Real.sqrt (charge N / E.ε N) + ((m₁c + 1 : ℕ) : ℝ) ^ 2 * Cfar * innerLen T N)))) := hsum
    _ = (nSteps (innerLen T N) te : ℝ) * (2 * (Cs * ((K₀ : ℝ) ^ 3 * Real.sqrt (charge N / E.ε N) + (K₀ : ℝ) ^ 2 * Cfar * innerLen T N))) +
        P * (2 * (Cs * (((m₁c + 1 : ℕ) : ℝ) ^ 3 * Real.sqrt (charge N / E.ε N) + ((m₁c + 1 : ℕ) : ℝ) ^ 2 * Cfar * innerLen T N))) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hPdef, Finset.sum_mul]
    _ = 2 * Cs * ((nSteps (innerLen T N) te : ℝ) * ((K₀ : ℝ) ^ 3 * Real.sqrt (charge N / E.ε N) + (K₀ : ℝ) ^ 2 * Cfar * innerLen T N) +
        P * (((m₁c + 1 : ℕ) : ℝ) ^ 3 * Real.sqrt (charge N / E.ε N) + ((m₁c + 1 : ℕ) : ℝ) ^ 2 * Cfar * innerLen T N)) := by
          ring
    _ ≤ 2 * Cs * (Cn * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left hnum' (mul_nonneg two_pos.le hCs.le)
    _ = 2 * Cs * Cn * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by ring

end ChaosF.Proofs
