module

public import Mathlib.Algebra.Order.Floor.Semifield
public import ChaosF.Final.Proofs.CrwTst3
public import ChaosF.Final.Proofs.CrwSum
public import ChaosF.Final.Proofs.TrjNearC
public import ChaosF.Section4.Proofs.FrameNearInputs
public import ChaosF.Section4.Proofs.TestedAnd

/-! # Part F, `crw_tested` (K6, prefix `crw`): the work bound in `Tested` form.

The first display `CrwFirst` is bounded on each inner step by the three pieces of `crw_step_split`: the pairs in the
list (`crw_step_ret`, with the pair counts of `crw_sum_steps`), the pairs in the fixed set of the block (`crw_fixed`,
regrouped over the inner steps by `crw_group_bound`), and the omitted pairs (second display of `FrameOmittedWorkStatement`).
The hypothesis `hSmall` is needed at all levels (the families at level `a + 2` are combined at level `a + 1`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset
open scoped ENNReal

theorem crw_tested (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad Cf cf a : ℝ)
    (ha : 0 < a) (hT : 0 < T) (hpad : 0 < pad)
    (hRun : FrameRunExistsStatement) (hOmi : FrameOmittedWorkStatement)
    (hSmall : ∀ a' : ℝ, 0 < a' → TrjSmallStmt ζ T pad Cf cf a') :
    ∃ C : ℝ, 0 < C ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.β = β → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt (crwQ (N := N) ζ β C) := by
  obtain ⟨χ, hχ⟩ := RepulsiveChaos.radialCutoff_exists
  obtain ⟨r, hr, mtR, NR, hRun'⟩ := hRun ζ hζ T pad Cf cf (a + 2) (by linarith)
  obtain ⟨Co, hCo, m, m₁, mtO, hOmi'⟩ := hOmi ζ hζ χ hχ T pad Cf cf (a + 2) (by linarith) r hr
  obtain ⟨cO, hcO, NO, hO'⟩ := hOmi' Co m
  obtain ⟨Cc, hCc, mtS, NS, hS'⟩ := crw_sum_steps ζ T pad Cf cf (a + 2) (hSmall (a + 2) (by linarith))
  obtain ⟨Cfar, hCfar, mtF, NF, hF'⟩ := trn_far_all T pad Cf cf (a + 2) (by linarith)
  obtain ⟨cx, hcx, Nfx, hfix⟩ := crw_fixed ζ hζ T pad Cf cf r hr
  obtain ⟨Cs, hCs, hret⟩ := crw_step_ret
  obtain ⟨Npart, hpart⟩ := partition_lengths_proof T hT
  obtain ⟨KA, hKA⟩ : ∃ KA : ℝ, KA = Cs * (((m₁ + 1 : ℕ) : ℝ) ^ 3 + ((m₁ + 1 : ℕ) : ℝ) ^ 2 * Cfar) := ⟨_, rfl⟩
  have hKA0 : 0 ≤ KA := by
    rw [hKA]
    have : (0 : ℝ) ≤ ((m₁ + 1 : ℕ) : ℝ) ^ 3 + ((m₁ + 1 : ℕ) : ℝ) ^ 2 * Cfar := by positivity
    exact mul_nonneg hCs.le this
  refine ⟨2 * KA * Cc + 2 * T + 2, by nlinarith [mul_nonneg (mul_nonneg two_pos.le hKA0) hCc.le],
    max (max mtR mtO + 1) (max mtS mtF + 1) + 1, max (max (max NR NO) (max NS NF)) (max Nfx Npart), ?_⟩
  intro E hE hζE hβE hET N hN hN2
  subst hβE
  subst hET
  have hNR : NR ≤ N := by omega
  have hNO : NO ≤ N := by omega
  have hNS : NS ≤ N := by omega
  have hNF : NF ≤ N := by omega
  have hNfx' : Nfx ≤ N := by omega
  have hNp : Npart ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hx0 : (0 : ℝ) < N := by linarith
  obtain ⟨hβ1, hβ2⟩ := hE.beta
  have hβ2' : E.β ≤ 1 := by linarith
  have hε : 0 < E.ε N := by unfold Env.ε coreRadius; positivity
  have hp1 : 1 ≤ likelihoodScale N := Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num [eta])
  -- the families, combined by `tested_and_proof`
  have hRunT := hRun' E hE hζE rfl N hNR hN2
  have hOT := hO' E hE hζE rfl N hNO hN2
  have hST := hS' E hE hζE rfl N hNS hN2
  have hFT := hF' E hE rfl N hNF hN2
  have hAB := tested_and_proof hN2 (a := a + 1) (a' := a + 2) (by linarith) hRunT hOT hp1
  have hCD := tested_and_proof hN2 (a := a + 1) (a' := a + 2) (by linarith) hST hFT hp1
  have hAll := tested_and_proof hN2 (a := a) (a' := a + 1) (le_refl _) hAB hCD hp1
  obtain ⟨𝒯, G, hcard, htest, hQ⟩ := hAll
  refine ⟨𝒯, G, hcard, htest, fun te hte Z hZs hG => ?_⟩
  obtain ⟨⟨⟨R, hR⟩, hOm⟩, ⟨hSum, hFar⟩⟩ := hQ te hte Z hZs hG
  have hZ : ∀ t, HasDerivAt Z (CoulombCutoff.particleField (coreForce ζ (E.ε N)) (Z t)) t := by
    intro t
    rw [← hζE]
    exact hZs.2 t
  have hZc : Continuous Z := continuous_iff_continuousAt.2 fun t => (hZ t).continuousAt
  have hd : ∀ t, DistinctPositions (Z t) := hZs.1
  have hdist : ∀ t, ∀ i j : Fin N, i ≠ j → (Z t i).1 ≠ (Z t j).1 := fun t => hZs.1 t
  have hKeq : ∀ x : Pos, E.K N x = coreForce ζ (E.ε N) x := fun x => by
    unfold Env.K
    rw [hζE]
  obtain ⟨hno, hni, -, hBig, -, hlenT, -, hbo, hoi⟩ := hpart N hNp
  have hh : 0 < innerLen E.T N := lt_of_lt_of_le (half_pos (by unfold scH powScale; positivity)) hlenT.1
  have hbl : blockLen E.T N = ((nOuter E.T N * nInner E.T N : ℕ) : ℝ) * innerLen E.T N := by
    rw [hbo, hoi]
    push_cast
    ring
  have hM : 0 < nOuter E.T N * nInner E.T N := Nat.mul_pos (by omega) (by omega)
  have hbl0 : 0 < blockLen E.T N :=
    lt_of_lt_of_le (half_pos (by unfold scBigH powScale; positivity)) hBig.1
  have hfl : ∀ j : ℕ, ⌊startOf (innerLen E.T N) j / blockLen E.T N⌋₊ = j / (nOuter E.T N * nInner E.T N) := by
    intro j
    rw [hbl]
    unfold startOf
    rw [mul_div_mul_right _ _ hh.ne']
    exact Nat.floor_div_eq_div j _
  have hJ : ∀ j : ℕ, (R.inner E Z te j).J = R.U E Z te (j / (nOuter E.T N * nInner E.T N)) := fun j => by
    show R.U E Z te ⌊startOf (innerLen E.T N) j / blockLen E.T N⌋₊ = _
    rw [hfl j]
  obtain ⟨k, hk⟩ := hte
  have hte0 : 0 ≤ te := by
    rw [hk]
    exact le_min hT.le (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hx0.le _))
  have hteT : te ≤ E.T := by
    rw [hk]
    exact min_le_left _ _
  obtain ⟨S, hSL, hSK⟩ := hOm R hR
  obtain ⟨-, hKsum⟩ := hSK S (fun j hj => ⟨subset_refl _, hSL j hj⟩)
  dsimp only at hKsum
  -- the omitted pieces
  have hKsum2 : ∑ j ∈ range (nSteps (innerLen E.T N) te),
      ∫ u in startOf (innerLen E.T N) j..endOf (innerLen E.T N) te j,
        crwSumP ζ (E.ε N) Z (crwPK (S j) (R.inner E Z te j).J (R.inner E Z te j).d Z) u ≤
      (N : ℝ) ^ (-cO) * likelihoodScale N := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hKsum
    apply intervalIntegral.integral_congr
    intro u _
    simp only [hKeq]
    exact (crw_K_eq ζ (E.ε N) Z (S j) (R.inner E Z te j).J (R.inner E Z te j).d u).symm
  have hKfin : ∑ j ∈ range (nSteps (innerLen E.T N) te),
      ∫ u in startOf (innerLen E.T N) j..endOf (innerLen E.T N) te j,
        crwSumP ζ (E.ε N) Z (crwPK (S j) (R.inner E Z te j).J (R.inner E Z te j).d Z) u ≤ N * E.ε N :=
    le_trans hKsum2 (crw_K_small N hN1 E.β hβ2 cO hcO)
  -- the list pieces
  have hq : charge N = (N : ℝ)⁻¹ := rfl
  have hAper : ∀ j ∈ range (nSteps (innerLen E.T N) te),
      ∫ u in startOf (innerLen E.T N) j..endOf (innerLen E.T N) te j,
        crwSumP ζ (E.ε N) Z (crwPA (S j) (E.ε N) Z) u ≤
      KA * (trjPairCount Z (startOf (innerLen E.T N) j) (endOf (innerLen E.T N) te j) (E.ε N) : ℝ) *
        (2 * (charge N / E.ε N)) := by
    intro j hj
    have hjn := Finset.mem_range.1 hj
    obtain ⟨h0, hab, hbte, hlen⟩ := trn_step_ab (innerLen E.T N) te hh j hjn
    have hεd : E.ε N ≤ (R.inner E Z te j).d := (crw_eps_lt_scd N hN2 E.β hβ1).le
    have hfar' : ∀ u ∈ Icc (R.inner E Z te j).a (R.inner E Z te j).b, ∀ l : Fin N,
        ∑ j' ∈ univ.erase l, charge N / max (R.inner E Z te j).d ‖(Z u l).1 - (Z u j').1‖ ^ 2 ≤ Cfar :=
      fun u hu l => hFar u ⟨le_trans h0 hu.1, le_trans hu.2 hbte⟩ l
    have hr1 := hret ζ hζ (E.ε N) hε N hN1 Z hZ hdist (R.inner E Z te j) hab (S j)
      (Co * logScale N ^ m) m₁ (hSL j hjn) hεd (crw_charge_le_eps N hN1 E.β hβ1 hβ2') Cfar hCfar.le hfar'
      (m₁ + 1) (by omega) (by push_cast; linarith)
    have eA : ∫ u in startOf (innerLen E.T N) j..endOf (innerLen E.T N) te j, crwSumP ζ (E.ε N) Z (crwPA (S j) (E.ε N) Z) u =
        ∫ u in startOf (innerLen E.T N) j..endOf (innerLen E.T N) te j, ∑ i ∈ S j, ∑ j' ∈ (S j).filter
          (fun j' => i < j' ∧ ‖(Z u i).1 - (Z u j').1‖ ≤ E.ε N),
            charge N * ‖coreForce ζ (E.ε N) ((Z u i).1 - (Z u j').1)‖ *
              min 1 (‖(Z u i).1 - (Z u j').1‖ + ‖(Z u i).2 - (Z u j').2‖) :=
      intervalIntegral.integral_congr fun u _ => (crw_A_eq ζ (E.ε N) Z (S j) u).symm
    rw [eA]
    have hsq : Real.sqrt (charge N / E.ε N) * ((R.inner E Z te j).b - (R.inner E Z te j).a) ≤
        charge N / E.ε N :=
      le_trans (mul_le_mul_of_nonneg_left hlen (Real.sqrt_nonneg _))
        (crw_sqrt_mul _ _ (div_nonneg (crw_charge_nonneg N) hε.le) hh.le
          (crw_h_sq_le N hN2 E.β hβ1 hβ2 _ hh.le hlenT.2))
    have hpos : 0 ≤ Cs * (((m₁ + 1 : ℕ) : ℝ) ^ 3 + ((m₁ + 1 : ℕ) : ℝ) ^ 2 * Cfar) *
        (trjPairCount Z (startOf (innerLen E.T N) j) (endOf (innerLen E.T N) te j) (E.ε N) : ℝ) := by
      have : (0 : ℝ) ≤ ((m₁ + 1 : ℕ) : ℝ) ^ 3 + ((m₁ + 1 : ℕ) : ℝ) ^ 2 * Cfar := by positivity
      exact mul_nonneg (mul_nonneg hCs.le this) (Nat.cast_nonneg _)
    calc _ ≤ Cs * (((m₁ + 1 : ℕ) : ℝ) ^ 3 + ((m₁ + 1 : ℕ) : ℝ) ^ 2 * Cfar) *
          (trjPairCount Z (startOf (innerLen E.T N) j) (endOf (innerLen E.T N) te j) (E.ε N) : ℝ) *
            (charge N / E.ε N + Real.sqrt (charge N / E.ε N) *
              ((R.inner E Z te j).b - (R.inner E Z te j).a)) := hr1
      _ ≤ Cs * (((m₁ + 1 : ℕ) : ℝ) ^ 3 + ((m₁ + 1 : ℕ) : ℝ) ^ 2 * Cfar) *
          (trjPairCount Z (startOf (innerLen E.T N) j) (endOf (innerLen E.T N) te j) (E.ε N) : ℝ) *
            (charge N / E.ε N + charge N / E.ε N) := mul_le_mul_of_nonneg_left (by linarith) hpos
      _ = KA * (trjPairCount Z (startOf (innerLen E.T N) j) (endOf (innerLen E.T N) te j) (E.ε N) : ℝ) *
          (2 * (charge N / E.ε N)) := by rw [hKA]; ring
  have hAsum : ∑ j ∈ range (nSteps (innerLen E.T N) te),
      ∫ u in startOf (innerLen E.T N) j..endOf (innerLen E.T N) te j,
        crwSumP ζ (E.ε N) Z (crwPA (S j) (E.ε N) Z) u ≤ 2 * KA * Cc * (N * E.ε N) := by
    have hKA2 : 0 ≤ KA * (2 * (charge N / E.ε N)) :=
      mul_nonneg hKA0 (by have := crw_charge_nonneg N; positivity)
    calc _ ≤ ∑ j ∈ range (nSteps (innerLen E.T N) te),
          KA * (trjPairCount Z (startOf (innerLen E.T N) j) (endOf (innerLen E.T N) te j) (E.ε N) : ℝ) *
            (2 * (charge N / E.ε N)) := Finset.sum_le_sum hAper
      _ = KA * (2 * (charge N / E.ε N)) * ∑ j ∈ range (nSteps (innerLen E.T N) te),
          (trjPairCount Z (startOf (innerLen E.T N) j) (endOf (innerLen E.T N) te j) (E.ε N) : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ KA * (2 * (charge N / E.ε N)) * (Cc * (N : ℝ) ^ 2 * (E.ε N) ^ 2) :=
          mul_le_mul_of_nonneg_left hSum hKA2
      _ = 2 * KA * Cc * (N * E.ε N) := by
          rw [hq]
          field_simp
  -- the block pieces
  have hblk : ∀ l < nSteps (blockLen E.T N) te,
      ∫ u in startOf (blockLen E.T N) l..endOf (blockLen E.T N) te l,
        crwSumP ζ (E.ε N) Z (crwPG (R.U E Z te l)) u ≤
      (N : ℝ) ^ (-(1 / 20 : ℝ)) * ((N : ℝ) * E.ε N * scBigH N) := by
    intro l hl
    have hf := hfix E hE hζE rfl N hNfx' hN2 Z hZs te ⟨hte0, hteT⟩ R hR l hl
    simp only [hKeq] at hf
    refine le_trans (le_of_eq (intervalIntegral.integral_congr fun u _ => ?_)) hf
    exact (crw_G_eq ζ (E.ε N) Z (R.U E Z te l) u).symm
  have hGb := crw_group_bound hζ hε hZc hd (R.U E Z te) (innerLen E.T N) hh te hte0
    (nOuter E.T N * nInner E.T N) hM (blockLen E.T N) hbl hbl0 _ hblk
  have hG : ∑ j ∈ range (nSteps (innerLen E.T N) te),
      ∫ u in startOf (innerLen E.T N) j..endOf (innerLen E.T N) te j,
        crwSumP ζ (E.ε N) Z (crwPG (R.inner E Z te j).J) u ≤ (2 * E.T + 1) * (N * E.ε N) := by
    have hG' : ∑ j ∈ range (nSteps (innerLen E.T N) te),
        ∫ u in startOf (innerLen E.T N) j..endOf (innerLen E.T N) te j,
          crwSumP ζ (E.ε N) Z (crwPG (R.inner E Z te j).J) u =
        ∑ j ∈ range (nSteps (innerLen E.T N) te),
          ∫ u in startOf (innerLen E.T N) j..endOf (innerLen E.T N) te j,
            crwSumP ζ (E.ε N) Z (crwPG (R.U E Z te (j / (nOuter E.T N * nInner E.T N)))) u :=
      Finset.sum_congr rfl fun j _ => by rw [hJ j]
    rw [hG']
    have hLs := crw_L_scBigH (scBigH N) (blockLen E.T N) te (crw_scBigH_pos N hN1)
      (crw_scBigH_le_one N hN1) hbl0 (by linarith [hBig.1]) hte0 (nSteps (blockLen E.T N) te) rfl
    have hc1 : (N : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
    have hnn : 0 ≤ (N : ℝ) * E.ε N * scBigH N := by
      have := crw_scBigH_pos N hN1
      positivity
    have hcle : (N : ℝ) ^ (-(1 / 20 : ℝ)) * ((N : ℝ) * E.ε N * scBigH N) ≤ (N : ℝ) * E.ε N * scBigH N :=
      mul_le_of_le_one_left hnn hc1
    calc _ ≤ (nSteps (blockLen E.T N) te : ℝ) * ((N : ℝ) ^ (-(1 / 20 : ℝ)) * ((N : ℝ) * E.ε N * scBigH N)) := hGb
      _ ≤ (nSteps (blockLen E.T N) te : ℝ) * ((N : ℝ) * E.ε N * scBigH N) :=
          mul_le_mul_of_nonneg_left hcle (Nat.cast_nonneg _)
      _ = ((nSteps (blockLen E.T N) te : ℝ) * scBigH N) * ((N : ℝ) * E.ε N) := by ring
      _ ≤ (2 * te + 1) * ((N : ℝ) * E.ε N) := mul_le_mul_of_nonneg_right hLs (by positivity)
      _ ≤ (2 * E.T + 1) * ((N : ℝ) * E.ε N) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  -- the total over the inner steps
  have hW_ii := crwSumP_ii hζ hε hZc hd (crwPW (E.ε N) Z) (crw_ms_PW (E.ε N) hZc) 0 te
  have hTotal : ∫ u in (0 : ℝ)..te, crwSumP ζ (E.ε N) Z (crwPW (E.ε N) Z) u ≤
      (2 * KA * Cc + 2 * E.T + 2) * (N * E.ε N) := by
    rw [trn_time_sum (innerLen E.T N) te _ hh hte0 hW_ii]
    calc _ ≤ ∑ j ∈ range (nSteps (innerLen E.T N) te),
          ((∫ u in startOf (innerLen E.T N) j..endOf (innerLen E.T N) te j,
              crwSumP ζ (E.ε N) Z (crwPA (S j) (E.ε N) Z) u) +
            (∫ u in startOf (innerLen E.T N) j..endOf (innerLen E.T N) te j,
              crwSumP ζ (E.ε N) Z (crwPG (R.inner E Z te j).J) u) +
            (∫ u in startOf (innerLen E.T N) j..endOf (innerLen E.T N) te j,
              crwSumP ζ (E.ε N) Z (crwPK (S j) (R.inner E Z te j).J (R.inner E Z te j).d Z) u)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjn := Finset.mem_range.1 hj
          obtain ⟨-, hab, -, -⟩ := trn_step_ab (innerLen E.T N) te hh j hjn
          exact crw_step_split hζ hε hZc hd (R.inner E Z te j) _ m₁ (S j) (hSL j hjn) hab
            ((crw_eps_lt_scd N hN2 E.β hβ1))
      _ = (∑ j ∈ range (nSteps (innerLen E.T N) te),
            ∫ u in startOf (innerLen E.T N) j..endOf (innerLen E.T N) te j,
              crwSumP ζ (E.ε N) Z (crwPA (S j) (E.ε N) Z) u) +
          (∑ j ∈ range (nSteps (innerLen E.T N) te),
            ∫ u in startOf (innerLen E.T N) j..endOf (innerLen E.T N) te j,
              crwSumP ζ (E.ε N) Z (crwPG (R.inner E Z te j).J) u) +
          ∑ j ∈ range (nSteps (innerLen E.T N) te),
            ∫ u in startOf (innerLen E.T N) j..endOf (innerLen E.T N) te j,
              crwSumP ζ (E.ε N) Z (crwPK (S j) (R.inner E Z te j).J (R.inner E Z te j).d Z) u := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ 2 * KA * Cc * (N * E.ε N) + (2 * E.T + 1) * (N * E.ε N) + N * E.ε N :=
          add_le_add (add_le_add hAsum hG) hKfin
      _ = (2 * KA * Cc + 2 * E.T + 2) * (N * E.ε N) := by ring
  -- conclusion: the first display
  unfold crwQ CrwFirst
  simp only [crw_work_eq]
  have hlint := crw_lint_eq (fun t => crwSumP ζ (coreRadius E.β N) Z (crwPW (coreRadius E.β N) Z) t) te hte0
    (fun t => crwSumP_nonneg ζ (coreRadius E.β N) Z _ t) hW_ii
  rw [hlint, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc (N : ℝ)⁻¹ * ∫ u in (0 : ℝ)..te, crwSumP ζ (E.ε N) Z (crwPW (E.ε N) Z) u
      ≤ (N : ℝ)⁻¹ * ((2 * KA * Cc + 2 * E.T + 2) * (N * E.ε N)) :=
        mul_le_mul_of_nonneg_left hTotal (by positivity)
    _ = (2 * KA * Cc + 2 * E.T + 2) * E.ε N := by
        field_simp

end ChaosF.Proofs
