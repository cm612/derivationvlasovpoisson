module

public import ChaosF.Section2.Proofs.VirialIntegral
public import ChaosF.Section2.Proofs.VirialAux

/-! # Part F, Section 2: the projected virial for a general force (node F-V1)

`vr_main` applies `vr_core_integral` to the flow `γ` of a collision-free entire solution of the particle system with a radial,
repulsive force `K` bounded by `A/(ε+|x|)^2`; `projected_virial_proof` is the frozen statement `projected_virial`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal
open RepulsiveChaos

/-- The exterior acceleration splits the full pair sum into the active and the inactive labels. -/
lemma vr_acc_split {N : ℕ} (K : Pos → Pos) (hK : General.FlowKernel K) (q : ℝ) (S : Finset (Fin N))
    (x : Fin N → Pos) (i : Fin N) :
    q • ∑ j, K (x i - x j) =
      (∑ l ∈ S, (q * ‖K (x i - x l)‖ / ‖x i - x l‖) • (x i - x l)) +
        q • ∑ j ∈ Finset.univ.filter (fun j => j ∉ S), K (x i - x j) := by
  have hS : Finset.univ.filter (fun j => j ∈ S) = S := by ext; simp
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ S) (fun j => K (x i - x j))
  rw [hS] at h
  rw [← h, smul_add]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  conv_lhs => rw [vr_K_eq_radial hK (x i - x l)]
  rw [smul_smul, mul_div_assoc]

/-- The projected virial along the flow of a collision-free entire solution. -/
theorem vr_main {N : ℕ} (K : Pos → Pos) (hK : General.FlowKernel K) (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε)
    (hKb : ∀ x, ‖K x‖ ≤ A / (ε + ‖x‖) ^ 2) (hN : 1 ≤ N) (γ : ℝ → Config N)
    (hγd : ∀ t, DistinctPositions (γ t))
    (hγ : ∀ t, HasDerivAt γ (CoulombCutoff.particleField K (γ t)) t)
    (a b : ℝ) (hab : a ≤ b) (k : ℕ) (hk : 1 ≤ k) (entry : Fin N → ℝ)
    (hcard : ∀ t ∈ Icc a b, (activeLabels entry t).card ≤ k) :
    (∫ t in Icc a b, ∑ i ∈ activeLabels entry t, ∑ j ∈ (activeLabels entry t).filter (fun j => i < j),
        pairAcceleration K (γ t) i j * (1 + ‖(γ t i).2 - (γ t j).2‖ / Real.sqrt (charge N / ε))) ≤
      24 * (24 / vr_c A) / vr_c A * ((k : ℝ) ^ 3 * Real.sqrt (charge N / ε) +
        k * ∫ t in Icc a b, ∑ i ∈ activeLabels entry t, ‖exteriorAcceleration K (activeLabels entry t) (γ t) i‖) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hq : 0 < charge N := by unfold charge; positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt (charge N / ε) := ⟨_, rfl⟩
  rw [← hsdef]
  have hs : 0 < s := by rw [hsdef]; exact Real.sqrt_pos.mpr (div_pos hq hε)
  have hsq : s ^ 2 = charge N / ε := by rw [hsdef]; exact Real.sq_sqrt (div_pos hq hε).le
  have hqeq : charge N = s ^ 2 * ε := by rw [hsq]; field_simp
  have hXc : ∀ i, Continuous fun t => (γ t i).1 := fun i => ((continuous_apply i).comp hγc).fst
  have hVc : ∀ i, Continuous fun t => (γ t i).2 := fun i => ((continuous_apply i).comp hγc).snd
  have hpair : ∀ i j, Continuous fun t => K ((γ t i).1 - (γ t j).1) :=
    fun i j => vr_pair_cont hK hγc hγd i j
  have hAc : ∀ i, Continuous fun t => charge N • ∑ j, K ((γ t i).1 - (γ t j).1) := fun i =>
    (continuous_finsetSum _ fun j _ => hpair i j).const_smul (charge N)
  have hFc : ∀ i j, Continuous fun t => pairAcceleration K (γ t) i j := fun i j => by
    unfold pairAcceleration
    exact continuous_const.mul (hpair i j).norm
  have hXd : ∀ i t, HasDerivAt (fun u => (γ u i).1) ((γ t i).2) t := by
    intro i t
    have hh := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) i).hasFDerivAt.comp_hasDerivAt t (hγ t)
    exact (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t hh
  have hVd : ∀ i t, HasDerivAt (fun u => (γ u i).2) (charge N • ∑ j, K ((γ t i).1 - (γ t j).1)) t := by
    intro i t
    have hh := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) i).hasFDerivAt.comp_hasDerivAt t (hγ t)
    have h := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t hh
    have hf : (CoulombCutoff.particleField K (γ t) i).2 = charge N • ∑ j, K ((γ t i).1 - (γ t j).1) := by
      show CoulombCutoff.particleForce K (γ t) i = _
      rw [vr_particleForce_eq hK]
      rfl
    change HasDerivAt (fun u => (γ u i).2) (CoulombCutoff.particleField K (γ t) i).2 t at h
    rwa [hf] at h
  have hcap : ∀ t i j, pairAcceleration K (γ t) i j ≤
      A * s ^ 2 * ε / (ε + ‖(γ t i).1 - (γ t j).1‖) ^ 2 := by
    intro t i j
    unfold pairAcceleration
    calc charge N * ‖K ((γ t i).1 - (γ t j).1)‖
        ≤ charge N * (A / (ε + ‖(γ t i).1 - (γ t j).1‖) ^ 2) :=
          mul_le_mul_of_nonneg_left (hKb _) hq.le
      _ = A * s ^ 2 * ε / (ε + ‖(γ t i).1 - (γ t j).1‖) ^ 2 := by rw [hqeq]; ring
  have hF0 : ∀ t i j, 0 ≤ pairAcceleration K (γ t) i j := fun t i j => by
    unfold pairAcceleration
    exact mul_nonneg hq.le (norm_nonneg _)
  have hFs : ∀ t i j, pairAcceleration K (γ t) i j = pairAcceleration K (γ t) j i := by
    intro t i j
    unfold pairAcceleration
    rw [show (γ t i).1 - (γ t j).1 = -((γ t j).1 - (γ t i).1) by abel, vr_norm_K_odd hK]
  have hFd : ∀ t i, pairAcceleration K (γ t) i i = 0 := by
    intro t i
    unfold pairAcceleration
    simp [vr_K_zero hK]
  have hacc : ∀ t i, charge N • ∑ j, K ((γ t i).1 - (γ t j).1) =
      (∑ l ∈ activeLabels entry t, (pairAcceleration K (γ t) i l / ‖(γ t i).1 - (γ t l).1‖) •
        ((γ t i).1 - (γ t l).1)) + exteriorAcceleration K (activeLabels entry t) (γ t) i := by
    intro t i
    unfold exteriorAcceleration pairAcceleration
    exact vr_acc_split K hK (charge N) (activeLabels entry t) (fun j => (γ t j).1) i
  obtain ⟨η, hη, hsep⟩ := virial_uniform_separation (fun t i => (γ t i).1) a b hab hXc
    (fun t _ i j hne => hγd t i j hne)
  have hext : ∀ t i, exteriorAcceleration K (activeLabels entry t) (γ t) i =
      ∑ j, (Iio (entry j)).indicator (fun t => charge N • K ((γ t i).1 - (γ t j).1)) t := by
    intro t i
    unfold exteriorAcceleration
    rw [Finset.smul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [activeLabels, Set.indicator_apply, not_le]
  have hEi := vr_E_integrable entry a b (fun t i => exteriorAcceleration K (activeLabels entry t) (γ t) i)
    (fun i j t => charge N • K ((γ t i).1 - (γ t j).1))
    (fun i j => (hpair i j).const_smul (charge N)) hext
  have hcard' : ∀ t ∈ Icc a b, ((activeLabels entry t).card : ℝ) ≤ k := fun t ht => by
    exact_mod_cast hcard t ht
  exact vr_core_integral A η ε (24 / vr_c A * k * s) s k entry a b hab hA hη hε hs hk1 rfl
    (fun t i => (γ t i).1) (fun t i => (γ t i).2)
    (fun t i => charge N • ∑ j, K ((γ t i).1 - (γ t j).1))
    (fun t i => exteriorAcceleration K (activeLabels entry t) (γ t) i)
    (fun t i j => pairAcceleration K (γ t) i j)
    hXc hVc hAc hXd hVd hsep hF0 hFs hFd hFc hcap hacc hcard' hEi

/-- **`projected_virial`** (frozen statement of `ChaosF/Section2/Virial.lean`), proved for every `General.FlowKernel` force. -/
theorem projected_virial_proof (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Pos → Pos), General.FlowKernel K → ∀ ε : ℝ, 0 < ε → (∀ x, ‖K x‖ ≤ A / (ε + ‖x‖) ^ 2) →
      ∀ N : ℕ, 1 ≤ N → ∀ Z : Config N, Z ∈ General.goodInitial K → ∀ a b : ℝ, a ≤ b → ∀ k : ℕ, 1 ≤ k →
      ∀ entry : Fin N → ℝ, (∀ t ∈ Icc a b, (activeLabels entry t).card ≤ k) →
        (∫ t in Icc a b, ∑ i ∈ activeLabels entry t, ∑ j ∈ (activeLabels entry t).filter (fun j => i < j),
            pairAcceleration K (General.flow K t Z) i j *
              (1 + ‖(General.flow K t Z i).2 - (General.flow K t Z j).2‖ / Real.sqrt (charge N / ε))) ≤
          C * ((k : ℝ) ^ 3 * Real.sqrt (charge N / ε) +
            k * ∫ t in Icc a b, ∑ i ∈ activeLabels entry t, ‖exteriorAcceleration K (activeLabels entry t) (General.flow K t Z) i‖) := by
  refine ⟨24 * (24 / vr_c A) / vr_c A, ?_, ?_⟩
  · have hc := vr_c_pos hA
    exact div_pos (mul_pos (by norm_num) (div_pos (by norm_num) hc)) hc
  intro K hK ε hε hKb N hN Z hZ a b hab k hk entry hcard
  obtain ⟨_, hd, hder⟩ := vr_flow_entire hZ
  exact vr_main K hK A ε hA hε hKb hN (fun t => General.flow K t Z) hd hder a b hab k hk entry hcard

end ChaosF.Proofs
