module
public import RieszChaos.ProofsB.SignCore.SgePathAt
public import RieszChaos.ProofsB.SignCore.SgePathGoodGeometry
public import RieszChaos.ProofsB.SignCore.SgePathTrialReg
public import RieszChaos.ProofsB.SignCore.SgePathSeedUniform
public import RieszChaos.ProofsB.SignCore.SgeWeightBlocks
public import RieszChaos.ProofsB.SignCore.Sgw1
public import RieszChaos.ProofsB.SignCore.Sgw2
public import RieszChaos.ProofsB.SignCore.Sgw3
public import RieszChaos.ProofsB.SignCore.Sgw4

@[expose] public section
open Set Filter Finset
open scoped Topology

namespace RieszChaos.ProofsB

/-- The uniform tested-path derivative bound in all particle marks for every
trial. Both the constant and the edge budget precede the particle count. -/
theorem sge_path_trial (D : CutTrial) (J n : ℕ) (hJ : 1 ≤ J) (hn : 1 ≤ n)
    {κ' : ℝ} (hκ : 0 ≤ κ') (hκ' : κ' < predictionKappa) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      ∀ (i j : Fin N) (Z : Config N), i ≠ j →
        PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z →
        ∀ p : Fin N, p = i ∨ p = j →
          SgePathMajorizes (sgeLabelWeight κ' D.row N D.flow.Φ s Z) J (sgePathBudget J (n+n))
            B (signH D.row N) p (fun k => scalePhase (signBPrime D.row N) (signH D.row N) (Z k))
            (sgePathCoordinates D.row (testedPath D.α D.χ D.row D.flow.Φ n s N i j p n)) := by
  let W := sgePathBudget J (n+n)
  have hd : (D.row.d : ℝ) < 1 := by
    obtain h | h := D.hrow <;> rw [h] <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hf := cut_path_trial D
  obtain ⟨hc, ht⟩ := sge_path_characteristic_jets D.hα hf D.flow D.clamped J hJ
  obtain ⟨B₀, hB₀, hseed⟩ := sge_path_seed_uniform hf D.flow J hc D.row D.hrow
  obtain ⟨C₀, hC₀, hF⟩ := sge_force_input D.hα D.hχ D.row D.hrow hd D.hd
  let A := ∑ k ∈ range (J+1), C₀ k * (2 : ℝ)^k * 9
  have hA : 0 ≤ A := sum_nonneg fun k _ => by have := hC₀ k; positivity
  have hA' (k : ℕ) (hk : k ≤ J) : C₀ k * (2 : ℝ)^k * 9 ≤ A :=
    single_le_sum (s := range (J+1)) (f := fun j => C₀ j * (2 : ℝ)^j * 9)
      (fun j _ => by have := hC₀ j; positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))
  obtain ⟨ε, C, E, hε, hE, hweights⟩ := sge_step_weights_of_G sgw_small sgw_mono sgw_mul sgw_step W
  let B := sgePathConstants J A C E B₀ (n+n)
  have hB : 1 ≤ B := hB₀.trans (sge_path_constants_mono J A C E B₀ (Nat.zero_le (n+n)))
  refine ⟨B, hB, ?_⟩
  have hρ := (tendsto_rpow_neg_atTop (show 0 < (predictionKappa - κ') / 2 by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hρ' : ∀ᶠ N : ℕ in atTop, (N : ℝ)^(-(predictionKappa-κ')/2) ≤ ε := by
    simpa only [Function.comp_apply, neg_div] using hρ.eventually (Iic_mem_nhds hε)
  filter_upwards [hρ', sge_label_edge (flow := D.flow) (χ := D.χ) D.hrow hκ' (C := 1) zero_le_one,
    sge_path_good_geometry D.flow D.hα hf D.hχ D.hrow D.hd, eventually_ge_atTop (1:ℕ)] with
    N hρN hEdge hGeo hN
  intro s hs i j Z hij hgood
  let x : Config N := fun k => scalePhase (signBPrime D.row N) (signH D.row N) (Z k)
  have hw := hweights (hEdge s Z hgood) hρN
  have hF' (e : SgePathStep) : ∃ F : PredictionScaledForceDerivInput D.α D.χ D.row N (e.radius D.row N) J,
      F.C = C₀ := by
    have hle := signBPrime_le_signB_le_signH D.row D.hrow hN
    apply hF hN
    · cases e <;> first | exact signB_pos' D.row hN | exact signBPrime_pos' D.row hN
    · cases e <;> first | exact hle.2 | exact hle.1.trans hle.2
  choose F hFC using hF'
  have hFbd : ∀ e k, 1 ≤ k → k ≤ J → (F e).C k * (2 : ℝ)^k * 9 ≤ A := by
    intro e k _ hk
    rw [hFC e]
    exact hA' k hk
  obtain ⟨hbg, htest⟩ := sge_path_trial_reg D hN hJ hs n i j F
  have hgeom := hGeo s hs n hn i j Z hij hgood
  have hb := (signBPrime_pos' D.row hN).ne'
  have hh := (signH_pos' D.row hN).ne'
  have hx : (fun k => unscalePhase (signBPrime D.row N) (signH D.row N) (x k)) = Z :=
    funext (fun k => unscalePhase_scalePhase hb hh (Z k))
  exact sge_path_at D.flow.characteristic D.hα D.hχ D.hrow hd D.hT.le hN hJ hn hκ hs Z x
    hA hB₀ hE F hFbd hw
    (fun p => hseed hN s hs p x _ (sge_labelWeight_nonneg κ' D.row hN D.flow.Φ s Z))
    hbg htest (by simpa only [sgePathCoordinates, hx] using hgeom)

/-- The same uniform statement includes zero updates, which are independent paths. -/
theorem sge_path_trial_all (D : CutTrial) (J n : ℕ) (hJ : 1 ≤ J)
    {κ' : ℝ} (hκ : 0 ≤ κ') (hκ' : κ' < predictionKappa) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      ∀ (i j : Fin N) (Z : Config N), i ≠ j →
        PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z →
        ∀ p : Fin N, p = i ∨ p = j →
          SgePathMajorizes (sgeLabelWeight κ' D.row N D.flow.Φ s Z) J (sgePathBudget J (n+n))
            B (signH D.row N) p (fun k => scalePhase (signBPrime D.row N) (signH D.row N) (Z k))
            (sgePathCoordinates D.row (testedPath D.α D.χ D.row D.flow.Φ n s N i j p n)) := by
  by_cases hn : n = 0
  · subst n
    have hf := cut_path_trial D
    obtain ⟨hc, _⟩ := sge_path_characteristic_jets D.hα hf D.flow D.clamped J hJ
    obtain ⟨B, hB, hseed⟩ := sge_path_seed_uniform hf D.flow J hc D.row D.hrow
    refine ⟨B, hB, ?_⟩
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    intro s hs i j Z _ _ p _
    exact hseed hN s hs p _ _ (sge_labelWeight_nonneg κ' D.row hN D.flow.Φ s Z)
  · exact sge_path_trial D J n hJ (by omega) hκ hκ'

#print axioms sge_path_trial
#print axioms sge_path_trial_all

end RieszChaos.ProofsB
