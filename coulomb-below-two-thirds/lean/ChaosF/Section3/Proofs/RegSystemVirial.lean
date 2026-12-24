module

public import ChaosF.Section3.Proofs.RegSystemExt
public import ChaosF.Section3.Proofs.HistoryCont
public import ChaosF.Section2.Proofs.VirialIntegral
public import ChaosF.Section2.Proofs.VirialSoftened
public import ChaosF.Section3.SparseDefs

/-! # Part F, Section 3: projected virial bound for a system with a subtracted common acceleration (FILE 4, prefix `sv_`)

The virial bound of Section 2 (`vr_core_integral`) is applied to a fixed set `A` of labels, on `[0,t]`, after a common
Galilean shift `H` (which leaves all pair distances unchanged) that removes a common acceleration `g` from the exterior. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology
open RepulsiveChaos

lemma sv_sigma_lt : 0 < 1 - sigmaStar := by unfold sigmaStar eta; norm_num

lemma sv_coreProfile_nonneg {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ coreProfile ζ r := by
  unfold coreProfile
  obtain ⟨h0, h1⟩ := hζ.mem_Icc r hr
  have hA : 0 ≤ r ^ (1 - sigmaStar) := Real.rpow_nonneg hr _
  have hB : 0 ≤ r ^ (-2 : ℝ) := Real.rpow_nonneg hr _
  exact add_nonneg (mul_nonneg h0 hA) (mul_nonneg (by linarith) hB)

lemma sv_charge_nonneg (N : ℕ) : 0 ≤ charge N := by
  unfold charge; positivity

lemma sv_charge_pos {N : ℕ} (hN : 1 ≤ N) : 0 < charge N := by
  unfold charge; exact inv_pos.2 (Nat.cast_pos.2 (by omega))

lemma sv_norm_coreForce {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {x : Pos} (hx : x ≠ 0) :
    ‖coreForce ζ ε x‖ = ε ^ (-2 : ℝ) * coreProfile ζ (‖x‖ / ε) := by
  have hc : 0 ≤ ε ^ (-2 : ℝ) * coreProfile ζ (‖x‖ / ε) :=
    mul_nonneg (Real.rpow_nonneg hε.le _) (sv_coreProfile_nonneg hζ (div_nonneg (norm_nonneg _) hε.le))
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [coreForce, if_neg hx, norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_of_nonneg hc,
    inv_mul_cancel₀ hnx, mul_one]

lemma sv_force_id {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (q : ℝ) (x : Pos) :
    (q * ‖coreForce ζ ε x‖ / ‖x‖) • x = q • coreForce ζ ε x := by
  by_cases hx : x = 0
  · subst hx; simp [coreForce]
  · have hcf : coreForce ζ ε x = (ε ^ (-2 : ℝ) * coreProfile ζ (‖x‖ / ε)) • (‖x‖⁻¹ • x) := by
      rw [coreForce, if_neg hx]
    rw [sv_norm_coreForce hζ hε hx, hcf, smul_smul, smul_smul]
    congr 1

lemma sv_coreForce_neg {ζ : ℝ → ℝ} {ε : ℝ} (x : Pos) : coreForce ζ ε (-x) = -coreForce ζ ε x := by
  by_cases hx : x = 0
  · subst hx; simp [coreForce]
  · rw [coreForce, coreForce, if_neg (neg_ne_zero.2 hx), if_neg hx, norm_neg, smul_neg, smul_neg]

lemma sv_norm_coreForce_cont {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) :
    Continuous fun x : Pos => ‖coreForce ζ ε x‖ := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x = 0
  · subst hx
    have hg : ContinuousAt (fun y : Pos => ε ^ (-2 : ℝ) * (‖y‖ / ε) ^ (1 - sigmaStar)) 0 :=
      continuousAt_const.mul ((continuous_norm.div_const ε).continuousAt.rpow_const (Or.inr sv_sigma_lt.le))
    have hev : ∀ᶠ y in 𝓝 (0 : Pos), ‖y‖ < 3 * ε / 4 :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (by simp only [norm_zero]; linarith)
    refine hg.congr ?_
    filter_upwards [hev] with y hy
    by_cases hy0 : y = 0
    · subst hy0
      simp [coreForce, Real.zero_rpow sv_sigma_lt.ne']
    · have hr : ‖y‖ / ε ≤ 3 / 4 := (div_le_iff₀ hε).2 (by linarith)
      have hz1 : ζ (‖y‖ / ε) = 1 := hζ.one_of_le _ (div_nonneg (norm_nonneg _) hε.le) hr
      rw [sv_norm_coreForce hζ hε hy0]
      simp [coreProfile, hz1]
  · exact (coreForce_contAt hζ.smooth.continuousOn hε hx).norm

lemma sv_image {N : ℕ} (A : Finset (Fin N)) :
    A = (Finset.univ : Finset (Fin A.card)).image (A.orderEmbOfFin rfl) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hx
    have hr : x ∈ Set.range (A.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i, hi⟩ := hr
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    exact Finset.orderEmbOfFin_mem A rfl i

lemma sv_reindex {N m : ℕ} (A : Finset (Fin N)) (σ : Fin m ↪o Fin N) (hA : A = Finset.univ.image σ)
    (f : Fin N → Fin N → ℝ) :
    ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), f i j =
      ∑ i' : Fin m, ∑ j' ∈ Finset.univ.filter (fun j' => i' < j'), f (σ i') (σ j') := by
  subst hA
  simp only [Finset.sum_filter]
  rw [Finset.sum_image (fun x _ y _ h => σ.injective h)]
  apply Finset.sum_congr rfl
  intro i' _
  rw [Finset.sum_image (fun x _ y _ h => σ.injective h)]
  apply Finset.sum_congr rfl
  intro j' _
  simp only [OrderEmbedding.lt_iff_lt]

lemma sv_sum_conv {N m : ℕ} (A : Finset (Fin N)) (σ : Fin m ↪o Fin N) (hA : A = Finset.univ.image σ)
    (f : Fin N → Pos) (i' : Fin m) (hf : f (σ i') = 0) :
    ∑ j ∈ A.erase (σ i'), f j = ∑ j' ∈ Finset.univ.erase i', f (σ j') := by
  rw [Finset.sum_erase A hf, hA, Finset.sum_image (fun x _ y _ h => σ.injective h)]
  exact (Finset.sum_erase Finset.univ (f := fun j' => f (σ j')) (a := i') hf).symm


lemma sv_virial_pos {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N)
    (A : Finset (Fin N)) (k : ℕ) (hk : 1 ≤ k) (hA : (A.card : ℝ) ≤ k) {t : ℝ} (htpos : 0 < t)
    (γ : ℝ → Config N) (e : ℝ → Fin N → Pos) (hsys : Sparse.IsSystem ζ ε A 0 t γ e)
    (g : ℝ → Pos) (hg : ContinuousOn g (Icc 0 t)) :
    (∫ u in (0:ℝ)..t, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), Sparse.pairF ζ ε (γ u) i j) ≤
      (24 * (24 / vr_c 8) / vr_c 8) * ((k : ℝ) ^ 3 * Real.sqrt (charge N / ε) +
        k * ∫ u in (0:ℝ)..t, ∑ i ∈ A, ‖e u i - g u‖) := by
  have ht : (0:ℝ) ≤ t := htpos.le
  have hq : 0 < charge N := sv_charge_pos hN
  have hsq : 0 < Real.sqrt (charge N / ε) := Real.sqrt_pos.2 (div_pos hq hε)
  have hsq2 : Real.sqrt (charge N / ε) ^ 2 = charge N / ε := Real.sq_sqrt (div_nonneg hq.le hε.le)
  obtain ⟨σ, hAeq⟩ : ∃ σ : Fin A.card ↪o Fin N, A = Finset.univ.image σ :=
    ⟨A.orderEmbOfFin rfl, sv_image A⟩
  have hmem : ∀ i' : Fin A.card, σ i' ∈ A := fun i' => by
    have h := Finset.mem_image_of_mem σ (Finset.mem_univ i')
    rw [← hAeq] at h
    exact h
  -- common acceleration and Galilean shift
  obtain ⟨ghat, hghat⟩ : ∃ ghat : ℝ → Pos, ghat = fun u => g (sv_clamp t u) := ⟨_, rfl⟩
  have hghat_c : Continuous ghat := by
    rw [hghat]; exact hg.comp_continuous (sv_clamp_continuous t) (fun u => sv_clamp_mem ht u)
  have hghat_eq : ∀ u ∈ Icc (0:ℝ) t, ghat u = g u := by
    intro u hu; rw [hghat]; simp only [sv_clamp_self hu]
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Pos, G = fun u => ∫ s in (0:ℝ)..u, ghat s := ⟨_, rfl⟩
  have hGd : ∀ u, HasDerivAt G (ghat u) u := by
    intro u; rw [hG]; exact (hghat_c.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun u => (hGd u).continuousAt
  obtain ⟨H, hH⟩ : ∃ H : ℝ → Pos, H = fun u => ∫ s in (0:ℝ)..u, G s := ⟨_, rfl⟩
  have hHd : ∀ u, HasDerivAt H (G u) u := by
    intro u; rw [hH]; exact (hGc.integral_hasStrictDerivAt 0 u).hasDerivAt
  -- shifted position and velocity, with the shifted acceleration
  have hpos : ∀ i' : Fin A.card, ∀ u ∈ Icc (0:ℝ) t,
      HasDerivWithinAt (fun s => (γ s (σ i')).1 - H s) ((γ u (σ i')).2 - G u) (Icc 0 t) u :=
    fun i' u hu => (hsys.position (σ i') (hmem i') u hu).sub (hHd u).hasDerivWithinAt
  have hsumc : ∀ (u : ℝ) (i' : Fin A.card),
      ∑ j ∈ A.erase (σ i'), coreForce ζ ε ((γ u (σ i')).1 - (γ u j).1) =
        ∑ j' ∈ Finset.univ.erase i', coreForce ζ ε ((γ u (σ i')).1 - (γ u (σ j')).1) :=
    fun u i' => sv_sum_conv A σ hAeq (fun j => coreForce ζ ε ((γ u (σ i')).1 - (γ u j).1)) i'
      (by simp [coreForce])
  have hvel : ∀ i' : Fin A.card, ∀ u ∈ Icc (0:ℝ) t,
      HasDerivWithinAt (fun s => (γ s (σ i')).2 - G s)
        (charge N • ∑ j' ∈ Finset.univ.erase i', coreForce ζ ε ((γ u (σ i')).1 - (γ u (σ j')).1)
          + e u (σ i') - ghat u) (Icc 0 t) u := by
    intro i' u hu
    refine ((hsys.velocity (σ i') (hmem i') u hu).sub (hGd u).hasDerivWithinAt).congr_deriv ?_
    rw [hsumc u i']
  have hacont : ∀ i' : Fin A.card, ContinuousOn (fun u => charge N • ∑ j' ∈ Finset.univ.erase i',
      coreForce ζ ε ((γ u (σ i')).1 - (γ u (σ j')).1) + e u (σ i') - ghat u) (Icc 0 t) := by
    intro i'
    have hcf : ∀ j' ∈ Finset.univ.erase i',
        ContinuousOn (fun u => coreForce ζ ε ((γ u (σ i')).1 - (γ u (σ j')).1)) (Icc 0 t) := by
      intro j' hj' u hu
      have hne : i' ≠ j' := (Finset.ne_of_mem_erase hj').symm
      have hx : (γ u (σ i')).1 - (γ u (σ j')).1 ≠ 0 :=
        sub_ne_zero.2 (hsys.distinct u hu (σ i') (hmem i') (σ j') (hmem j')
          (fun h => hne (σ.injective h)))
      have hc : ContinuousWithinAt (fun s => (γ s (σ i')).1 - (γ s (σ j')).1) (Icc 0 t) u :=
        (hsys.position (σ i') (hmem i') u hu).continuousWithinAt.sub
          (hsys.position (σ j') (hmem j') u hu).continuousWithinAt
      have hgc : ContinuousAt (coreForce ζ ε)
          ((fun s => (γ s (σ i')).1 - (γ s (σ j')).1) u) :=
        coreForce_contAt hζ.smooth.continuousOn hε hx
      exact ContinuousAt.comp_continuousWithinAt (f := fun s => (γ s (σ i')).1 - (γ s (σ j')).1) (x := u) hgc hc
    have hsum : ContinuousOn (fun u => ∑ j' ∈ Finset.univ.erase i',
        coreForce ζ ε ((γ u (σ i')).1 - (γ u (σ j')).1)) (Icc 0 t) :=
      continuousOn_finsetSum _ hcf
    have h1 : ContinuousOn (fun u => charge N • ∑ j' ∈ Finset.univ.erase i',
        coreForce ζ ε ((γ u (σ i')).1 - (γ u (σ j')).1)) (Icc 0 t) :=
      hsum.const_smul (charge N)
    have h2 : ContinuousOn (fun u => charge N • ∑ j' ∈ Finset.univ.erase i',
        coreForce ζ ε ((γ u (σ i')).1 - (γ u (σ j')).1) + e u (σ i')) (Icc 0 t) :=
      ContinuousOn.add h1 (hsys.exterior (σ i') (hmem i'))
    exact ContinuousOn.sub h2 hghat_c.continuousOn
  -- extension to all of ℝ
  have hext : ∀ i' : Fin A.card, ∃ P V Acc : ℝ → Pos, (∀ u, HasDerivAt P (V u) u) ∧
      (∀ u, HasDerivAt V (Acc u) u) ∧ Continuous Acc ∧ ∀ u ∈ Icc (0:ℝ) t,
        P u = (γ u (σ i')).1 - H u ∧ V u = (γ u (σ i')).2 - G u ∧
          Acc u = charge N • ∑ j' ∈ Finset.univ.erase i',
            coreForce ζ ε ((γ u (σ i')).1 - (γ u (σ j')).1) + e u (σ i') - ghat u :=
    fun i' => sv_extend htpos (fun s => (γ s (σ i')).1 - H s) (fun s => (γ s (σ i')).2 - G s)
      (fun u => charge N • ∑ j' ∈ Finset.univ.erase i',
        coreForce ζ ε ((γ u (σ i')).1 - (γ u (σ j')).1) + e u (σ i') - ghat u)
      (hpos i') (hvel i') (hacont i')
  choose Pf Vf Af hPd hVd hAc hvals using hext
  have hXc : ∀ i', Continuous fun u => Pf i' u :=
    fun i' => continuous_iff_continuousAt.2 fun u => (hPd i' u).continuousAt
  have hVc : ∀ i', Continuous fun u => Vf i' u :=
    fun i' => continuous_iff_continuousAt.2 fun u => (hVd i' u).continuousAt
  have hdist : ∀ u ∈ Icc (0:ℝ) t, ∀ i' j' : Fin A.card, i' ≠ j' → Pf i' u ≠ Pf j' u := by
    intro u hu i' j' hne h
    rw [(hvals i' u hu).1, (hvals j' u hu).1] at h
    exact hsys.distinct u hu (σ i') (hmem i') (σ j') (hmem j')
      (fun h' => hne (σ.injective h')) (sub_left_inj.1 h)
  have hdiff : ∀ u ∈ Icc (0:ℝ) t, ∀ i' j' : Fin A.card,
      Pf i' u - Pf j' u = (γ u (σ i')).1 - (γ u (σ j')).1 := by
    intro u hu i' j'
    rw [(hvals i' u hu).1, (hvals j' u hu).1, sub_sub_sub_cancel_right]
  obtain ⟨η, hη, hsep⟩ := virial_uniform_separation (fun u i' => Pf i' u) 0 t ht
    (fun i' => hXc i') (fun u hu i' j' hne => hdist u hu i' j' hne)
  have hsumA : ∀ f : Fin N → ℝ, ∑ i ∈ A, f i = ∑ i' : Fin A.card, f (σ i') := fun f => by
    have h := Finset.sum_image (s := (Finset.univ : Finset (Fin A.card))) (f := f) (g := σ)
      (fun x _ y _ h => σ.injective h)
    rw [← hAeq] at h
    exact h
  -- the force, the pair bound, and the exterior of the extended system
  obtain ⟨F, hF⟩ : ∃ F : ℝ → Fin A.card → Fin A.card → ℝ,
      F = fun u i j => charge N * ‖coreForce ζ ε (Pf i u - Pf j u)‖ := ⟨_, rfl⟩
  have hact : ∀ u ∈ Icc (0:ℝ) t, activeLabels (fun _ : Fin A.card => (0:ℝ)) u = Finset.univ := by
    intro u hu
    unfold activeLabels
    exact Finset.filter_true_of_mem (fun i _ => hu.1)
  have hF0 : ∀ u i j, 0 ≤ F u i j := by
    intro u i j; simp only [hF]; exact mul_nonneg hq.le (norm_nonneg _)
  have hFs : ∀ u i j, F u i j = F u j i := by
    intro u i j; simp only [hF]
    rw [show Pf i u - Pf j u = -(Pf j u - Pf i u) from (neg_sub _ _).symm, sv_coreForce_neg, norm_neg]
  have hFd : ∀ u i, F u i i = 0 := by
    intro u i; simp only [hF, sub_self]; simp [coreForce]
  have hFc : ∀ i j, Continuous fun u => F u i j := by
    intro i j; simp only [hF]
    exact continuous_const.mul ((sv_norm_coreForce_cont hζ hε).comp ((hXc i).sub (hXc j)))
  have hcap : ∀ u i j, F u i j ≤ 8 * Real.sqrt (charge N / ε) ^ 2 * ε / (ε + ‖Pf i u - Pf j u‖) ^ 2 := by
    intro u i j
    simp only [hF]
    rw [hsq2]
    have h8 := coreForce_le_softened_proof ζ hζ hε (Pf i u - Pf j u)
    have heq : 8 * (charge N / ε) * ε / (ε + ‖Pf i u - Pf j u‖) ^ 2
        = charge N * (8 / (ε + ‖Pf i u - Pf j u‖) ^ 2) := by
      field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_left h8 hq.le
  obtain ⟨E, hE⟩ : ∃ E : ℝ → Fin A.card → Pos, E = fun u i => Af i u -
      ∑ l ∈ activeLabels (fun _ : Fin A.card => (0:ℝ)) u, (F u i l / ‖Pf i u - Pf l u‖) • (Pf i u - Pf l u) :=
    ⟨_, rfl⟩
  have hacc : ∀ u i, Af i u = (∑ l ∈ activeLabels (fun _ : Fin A.card => (0:ℝ)) u,
      (F u i l / ‖Pf i u - Pf l u‖) • (Pf i u - Pf l u)) + E u i := by
    intro u i; simp only [hE]; abel
  have hEu : ∀ u ∈ Icc (0:ℝ) t, ∀ i' : Fin A.card, E u i' = e u (σ i') - g u := by
    intro u hu i'
    simp only [hE]
    rw [hact u hu]
    have hS : ∑ l ∈ (Finset.univ : Finset (Fin A.card)), (F u i' l / ‖Pf i' u - Pf l u‖) • (Pf i' u - Pf l u)
        = charge N • ∑ j' ∈ Finset.univ.erase i', coreForce ζ ε ((γ u (σ i')).1 - (γ u (σ j')).1) := by
      have h1 : ∀ l, (F u i' l / ‖Pf i' u - Pf l u‖) • (Pf i' u - Pf l u)
          = charge N • coreForce ζ ε ((γ u (σ i')).1 - (γ u (σ l)).1) := by
        intro l
        simp only [hF]
        rw [hdiff u hu i' l]
        exact sv_force_id hζ hε (charge N) _
      simp only [h1]
      rw [Finset.smul_sum]
      exact (Finset.sum_erase Finset.univ
        (f := fun l => charge N • coreForce ζ ε ((γ u (σ i')).1 - (γ u (σ l)).1)) (a := i')
        (by simp [coreForce])).symm
    rw [hS, (hvals i' u hu).2.2, hghat_eq u hu]
    abel
  have hEq : ∀ u ∈ Icc (0:ℝ) t, ∑ i ∈ activeLabels (fun _ : Fin A.card => (0:ℝ)) u, ‖E u i‖
      = ∑ i' : Fin A.card, ‖e u (σ i') - g u‖ := by
    intro u hu
    rw [hact u hu]
    exact Finset.sum_congr rfl fun i' _ => by rw [hEu u hu i']
  have hcont : ContinuousOn (fun s => ∑ i' : Fin A.card, ‖e s (σ i') - g s‖) (Icc 0 t) :=
    continuousOn_finsetSum _ fun i' _ => ((hsys.exterior (σ i') (hmem i')).sub hg).norm
  have hEi : IntegrableOn (fun s => ∑ i ∈ activeLabels (fun _ : Fin A.card => (0:ℝ)) s, ‖E s i‖) (Icc 0 t) :=
    hcont.integrableOn_Icc.congr_fun (fun u hu => (hEq u hu).symm) measurableSet_Icc
  have hcard : ∀ u ∈ Icc (0:ℝ) t, ((activeLabels (fun _ : Fin A.card => (0:ℝ)) u).card : ℝ) ≤ k := by
    intro u hu
    rw [hact u hu, Finset.card_univ, Fintype.card_fin]
    exact hA
  -- the virial integral on the labels of the extended system
  have key := vr_core_integral 8 η ε (24 / vr_c 8 * (k:ℝ) * Real.sqrt (charge N / ε))
    (Real.sqrt (charge N / ε)) (k:ℝ) (fun _ : Fin A.card => (0:ℝ)) 0 t ht (by norm_num) hη hε hsq
    (by exact_mod_cast hk) rfl (fun u i => Pf i u) (fun u i => Vf i u) (fun u i => Af i u) E F
    hXc hVc (fun i => hAc i) (fun i s => hPd i s) (fun i s => hVd i s) hsep hF0 hFs hFd hFc hcap
    hacc hcard hEi
  -- identify the integrals
  have hLHS : ∫ u in Icc (0:ℝ) t, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), Sparse.pairF ζ ε (γ u) i j
      = ∫ u in Icc (0:ℝ) t, ∑ i' : Fin A.card, ∑ j' ∈ Finset.univ.filter (fun j' => i' < j'), F u i' j' := by
    refine setIntegral_congr_fun measurableSet_Icc (fun u hu => ?_)
    refine (sv_reindex A σ hAeq (fun i j => Sparse.pairF ζ ε (γ u) i j)).trans
      (Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_)
    rw [hF]
    simp only [Sparse.pairF]
    rw [hdiff u hu i' j']
  have hIntF : IntegrableOn (fun u => ∑ i' : Fin A.card, ∑ j' ∈ Finset.univ.filter (fun j' => i' < j'),
      F u i' j') (Icc 0 t) := by
    apply Continuous.integrableOn_Icc
    exact continuous_finsetSum _ fun i' _ => continuous_finsetSum _ fun j' _ => hFc i' j'
  have hIntU : IntegrableOn (fun u => ∑ i' : Fin A.card, ∑ j' ∈ Finset.univ.filter (fun j' => i' < j'),
      F u i' j' * (1 + ‖Vf i' u - Vf j' u‖ / Real.sqrt (charge N / ε))) (Icc 0 t) := by
    apply Continuous.integrableOn_Icc
    refine continuous_finsetSum _ fun i' _ => continuous_finsetSum _ fun j' _ => (hFc i' j').mul ?_
    exact continuous_const.add (((hVc i').sub (hVc j')).norm.div_const _)
  have hkeyL : ∫ u in Icc (0:ℝ) t, ∑ i ∈ activeLabels (fun _ : Fin A.card => (0:ℝ)) u,
        ∑ j ∈ (activeLabels (fun _ : Fin A.card => (0:ℝ)) u).filter (fun j => i < j),
          F u i j * (1 + ‖Vf i u - Vf j u‖ / Real.sqrt (charge N / ε))
      = ∫ u in Icc (0:ℝ) t, ∑ i' : Fin A.card, ∑ j' ∈ Finset.univ.filter (fun j' => i' < j'),
          F u i' j' * (1 + ‖Vf i' u - Vf j' u‖ / Real.sqrt (charge N / ε)) := by
    refine setIntegral_congr_fun measurableSet_Icc (fun u hu => ?_)
    simp only [hact u hu]
  have hEE : ∫ u in Icc (0:ℝ) t, ∑ i ∈ activeLabels (fun _ : Fin A.card => (0:ℝ)) u, ‖E u i‖
      = ∫ u in Icc (0:ℝ) t, ∑ i ∈ A, ‖e u i - g u‖ := by
    refine setIntegral_congr_fun measurableSet_Icc (fun u hu => ?_)
    exact (hEq u hu).trans (hsumA (fun i => ‖e u i - g u‖)).symm
  simp only [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
  rw [hLHS]
  calc ∫ u in Icc (0:ℝ) t, ∑ i' : Fin A.card, ∑ j' ∈ Finset.univ.filter (fun j' => i' < j'), F u i' j'
      ≤ ∫ u in Icc (0:ℝ) t, ∑ i' : Fin A.card, ∑ j' ∈ Finset.univ.filter (fun j' => i' < j'),
          F u i' j' * (1 + ‖Vf i' u - Vf j' u‖ / Real.sqrt (charge N / ε)) := by
        apply setIntegral_mono_on hIntF hIntU measurableSet_Icc
        intro u _
        refine Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun j' _ => ?_
        refine le_mul_of_one_le_right (hF0 u i' j') ?_
        have h1 := norm_nonneg (Vf i' u - Vf j' u)
        have h2 := div_nonneg h1 hsq.le
        linarith
    _ = ∫ u in Icc (0:ℝ) t, ∑ i ∈ activeLabels (fun _ : Fin A.card => (0:ℝ)) u,
          ∑ j ∈ (activeLabels (fun _ : Fin A.card => (0:ℝ)) u).filter (fun j => i < j),
            F u i j * (1 + ‖Vf i u - Vf j u‖ / Real.sqrt (charge N / ε)) := hkeyL.symm
    _ ≤ (24 * (24 / vr_c 8) / vr_c 8) * ((k:ℝ) ^ 3 * Real.sqrt (charge N / ε) +
          k * ∫ u in Icc (0:ℝ) t, ∑ i ∈ activeLabels (fun _ : Fin A.card => (0:ℝ)) u, ‖E u i‖) := key
    _ = (24 * (24 / vr_c 8) / vr_c 8) * ((k:ℝ) ^ 3 * Real.sqrt (charge N / ε) +
          k * ∫ u in Icc (0:ℝ) t, ∑ i ∈ A, ‖e u i - g u‖) := by rw [hEE]

theorem sv_projected_virial : ∃ C : ℝ, 0 < C ∧ ∀ (ζ : ℝ → ℝ), Cutoff ζ → ∀ {ε : ℝ}, 0 < ε →
    ∀ {N : ℕ}, 1 ≤ N → ∀ (A : Finset (Fin N)) (k : ℕ), 1 ≤ k → (A.card : ℝ) ≤ k →
    ∀ {t : ℝ}, 0 ≤ t → ∀ (γ : ℝ → Config N) (e : ℝ → Fin N → Pos),
      Sparse.IsSystem ζ ε A 0 t γ e → ∀ (g : ℝ → Pos), ContinuousOn g (Icc 0 t) →
      (∫ u in (0:ℝ)..t, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), Sparse.pairF ζ ε (γ u) i j) ≤
        C * ((k : ℝ) ^ 3 * Real.sqrt (charge N / ε) +
          k * ∫ u in (0:ℝ)..t, ∑ i ∈ A, ‖e u i - g u‖) := by
  have hC : 0 < 24 * (24 / vr_c 8) / vr_c 8 := by
    have h8 : 0 < vr_c 8 := vr_c_pos (by norm_num)
    exact div_pos (mul_pos (by norm_num) (div_pos (by norm_num) h8)) h8
  refine ⟨24 * (24 / vr_c 8) / vr_c 8, hC, fun ζ hζ ε hε N hN A k hk hA t ht γ e hsys g hg => ?_⟩
  rcases ht.eq_or_lt with h0 | htpos
  · subst h0
    simp only [intervalIntegral.integral_same, mul_zero, add_zero]
    exact mul_nonneg hC.le (by positivity)
  · exact sv_virial_pos hζ hε hN A k hk hA htpos γ e hsys g hg

end ChaosF.Proofs
