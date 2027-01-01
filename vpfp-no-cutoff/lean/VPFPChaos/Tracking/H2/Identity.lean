module

public import VPFPChaos.Tracking.H2.TimeDeriv
public import VPFPChaos.Tracking.H2.Support
public import VPFPChaos.Tracking.H2.RetainedForce
public import VPFPChaos.Tracking.H2.AlgebraTools
public import VPFPChaos.Infra.Dynkin.Surviving

/-!
# H2 forward identity: the weighted generator computation

On the interior of the backward slab, the time derivative, the `n`-particle generator of
the weighted test and the signed rate combine to the `k`-particle generator with drift
`trkH2_drift`, the projected flux `trkH2_fluxAt` and the scalar source `trkH2_sourceAt`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin

/-- The backward PDE rewritten in terms of an arbitrary velocity drift `β`. -/
lemma trkH2_pde_identity {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) t) {n : ℕ} (β : Fin n → Pos)
    (z : Fin n → Phase) (j : Fin n) :
    fderiv ℝ (fun r : ℝ => u r (z j)) s 1
      + inner ℝ (z j).2 (gradient (fun x : Pos => u s (x, (z j).2)) (z j).1)
      + inner ℝ (β j) (Gfun s (z j))
      + ν * Laplacian.laplacian (fun v : Pos => u s ((z j).1, v)) (z j).2 =
    inner ℝ (β j - E s (z j).1) (Gfun s (z j)) := by
  have hp := hB.pde s ⟨hs.1.le, hs.2.le⟩ (z j)
  have hg := hB.grad_eq s (z j)
  rw [← hg] at hp
  rw [inner_sub_left]
  linarith

/-- The exterior force difference `β_j - E_j` expanded with the force decomposition. -/
lemma trkH2_force_exterior_sum {φ : Pos → ℝ} (hφ : trkH2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    (E : ℝ → Pos → Pos) (N : ℕ) {n k : ℕ} (hk : k ≤ n) (s : ℝ)
    (Gfun : ℝ → Phase → Pos) (z : Fin n → Phase) :
    (∑ j : Fin n, if k ≤ (j : ℕ) then
        inner ℝ (trkH2_forceN N z j - E s (z j).1) (Gfun s (z j)) else 0)
      = (∑ j : Fin n, if k ≤ (j : ℕ) then
          inner ℝ (trkH2_c φ a N E (fun _ => z) s j) (Gfun s (z j)) else 0)
        + (N : ℝ)⁻¹ * (∑ j : Fin n, if k ≤ (j : ℕ) then
            ∑ i : Fin n, if i ≠ j then
              inner ℝ (trkH2_A φ a ((z j).1 - (z i).1)) (Gfun s (z j)) else 0
            else 0) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : k ≤ (j : ℕ)
  · simp only [hj, ↓reduceIte]
    have hdec := trkH2_forceN_decomp hφ ha E N s z j
    have hc : trkH2_D φ a N E (fun _ => z) s (z j).1 =
        trkH2_c φ a N E (fun _ => z) s j := rfl
    rw [hdec, hc]
    have hdiff : E s (z j).1 + trkH2_c φ a N E (fun _ => z) s j
          + (N : ℝ)⁻¹ • ∑ i ∈ Finset.univ.erase j,
              trkH2_A φ a ((z j).1 - (z i).1) - E s (z j).1
        = trkH2_c φ a N E (fun _ => z) s j
          + (N : ℝ)⁻¹ • ∑ i ∈ Finset.univ.erase j,
              trkH2_A φ a ((z j).1 - (z i).1) := by
      abel
    rw [hdiff, inner_add_left, real_inner_smul_left,
      trkH2_sum_erase_eq_ite_ne (M := Pos) j
        (fun i : Fin n => trkH2_A φ a ((z j).1 - (z i).1)),
      sum_inner]
    have hinner : ∀ i : Fin n,
        inner ℝ (if i ≠ j then trkH2_A φ a ((z j).1 - (z i).1) else 0)
            (Gfun s (z j))
          = if i ≠ j then
              inner ℝ (trkH2_A φ a ((z j).1 - (z i).1)) (Gfun s (z j)) else 0 := by
      intro i
      by_cases hij : i ≠ j <;> simp [hij]
    simp_rw [hinner]
  · simp [hj]
/-- **Weighted generator identity.** On the interior of the backward slab, the time
derivative of the weighted test, the signed rate and the `n`-particle generator combine
to the `k`-particle drift, the projected flux and the scalar source. -/
theorem trkH2_weighted_genK_identity
    {φ : Pos → ℝ} (hφ : trkH2_Mollifier φ) {N n k : ℕ} (hN : 1 ≤ N) (hk : k ≤ n)
    {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    (hB : trkH2_Backward ν t E u Gfun)
    {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (mfun : ℝ → ℝ) (α : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) t)
    (z : Fin n → Phase) :
    fderiv ℝ (fun r : ℝ => trkH2_weightedTest (n := n) hk ψ u mfun t α r z) s 1
      - trkH2_rate φ N E Gfun α s z *
          trkH2_weightedTest (n := n) hk ψ u mfun t α s z
      + genK ν (trkH2_weightedTest (n := n) hk ψ u mfun t α s) z
          (fun i : Fin n => trkH2_forceN N z i)
    = Real.exp (α * trkH2_extPhi k u mfun t s z) *
        (genK ν ψ (trkH2_sub hk z)
            (trkH2_drift φ (trkH2_a N) N E k s (trkH2_sub hk z))
          + trkH2_fluxAt φ (trkH2_a N) N E hk s ψ z
          + trkH2_psiPre hk ψ z *
              trkH2_sourceAt φ N ν E k hk α Gfun s z) := by
  have ha : 0 < trkH2_a N := trkH2_a_pos hN
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hu : ContDiff ℝ 2 (fun z : Phase => u s z) :=
    trkH2_contDiff_u_s hB ⟨hs.1.le, hs.2.le⟩
  let β : Fin n → Pos := fun i => trkH2_forceN N z i
  let subz : Fin k → Phase := trkH2_sub hk z
  let d : Fin k → Pos := trkH2_drift φ (trkH2_a N) N E k s subz
  let P : ℝ := trkH2_psiPre hk ψ z
  let Efac : ℝ := Real.exp (α * trkH2_extPhi k u mfun t s z)
  let F : ℝ → (Fin n → Phase) → ℝ := trkH2_weightedTest (n := n) hk ψ u mfun t α
  have hgenPsiSplit : genK ν (trkH2_psiPre hk ψ) z β =
      genK ν ψ subz d + trkH2_fluxAt φ (trkH2_a N) N E hk s ψ z := by
    let extra : Fin k → Pos := fun l =>
      trkH2_c φ (trkH2_a N) N E (fun _ => z) s (Fin.castLE hk l)
        + (N : ℝ)⁻¹ • ∑ j : Fin n, if k ≤ (j : ℕ) then
            trkH2_A φ (trkH2_a N) ((z (Fin.castLE hk l)).1 - (z j).1) else 0
    have hβsplit : (fun l : Fin k => β (Fin.castLE hk l)) = d + extra := by
      funext l
      rw [Pi.add_apply]
      have h := trkH2_forceN_retained hφ ha E N hk s z l
      simpa [β, d, extra, subz] using h
    have hsub := genK_sub_drift ν (ψ := ψ) subz
      (fun l : Fin k => β (Fin.castLE hk l)) d
    rw [hβsplit] at hsub
    have hβminus : ∀ i : Fin k, β (Fin.castLE hk i) - d i = extra i := by
      intro i
      have hi := congrFun hβsplit i
      rw [Pi.add_apply] at hi
      rw [hi]
      abel
    simp_rw [hβminus] at hsub
    have hflux : (∑ l : Fin k, inner ℝ (extra l)
        (gradient (fun v : Pos => ψ (Function.update subz l ((subz l).1, v)))
          (subz l).2)) = trkH2_fluxAt φ (trkH2_a N) N E hk s ψ z := rfl
    rw [hflux] at hsub
    have hpsi := trkH2_genK_psiPre hk ν hψ2 z β
    rw [hpsi]
    have hβeq : genK ν ψ subz (fun l : Fin k => β (Fin.castLE hk l)) =
        genK ν ψ subz (d + extra) := by rw [hβsplit]
    rw [hβeq]
    linarith
  have htime := trkH2_timeDeriv_weightedTest hB hk hψ mfun α hs z
  have hgenF := trkH2_weightedTest_genK (ν := ν) hk hψ2 u mfun t s hu α z β
  have hgenE := trkH2_genK_extExp k n ν u mfun t s hu α Gfun (fun w => hB.grad_eq s w) z β
  have hgenF' : genK ν (F s) z β =
      P * genK ν (fun w : Fin n → Phase =>
          Real.exp (α * trkH2_extPhi k u mfun t s w)) z β
        + Efac * genK ν (trkH2_psiPre hk ψ) z β := by
    simpa [F, P, Efac] using hgenF
  change fderiv ℝ (fun r : ℝ => F r z) s 1
      - trkH2_rate φ N E Gfun α s z * F s z + genK ν (F s) z β = _
  rw [htime, hgenF', hgenE, hgenPsiSplit]
  -- Normalize the two factors `P` and `Efac` and introduce scalar abbreviations.
  simp only [F, P, Efac, trkH2_weightedTest, trkH2_psiPre, trkH2_rate]
  set A : ℝ := ∑ j : Fin n, if k ≤ (j : ℕ) then
    fderiv ℝ (fun r : ℝ => u r (z j)) s 1 else 0
  set B : ℝ := ∑ j : Fin n, if k ≤ (j : ℕ) then
    (inner ℝ (z j).2 (gradient (fun x : Pos => u s (x, (z j).2)) (z j).1)
      + inner ℝ (β j) (Gfun s (z j))
      + ν * Laplacian.laplacian (fun v : Pos => u s ((z j).1, v)) (z j).2) else 0
  set C : ℝ := ∑ j : Fin n, if k ≤ (j : ℕ) then ‖Gfun s (z j)‖ ^ 2 else 0
  set call : ℝ := ∑ j : Fin n,
    inner ℝ (trkH2_c φ (trkH2_a N) N E (fun _ => z) s j) (Gfun s (z j))
  set K : ℝ := genK ν ψ (trkH2_sub hk z)
    (trkH2_drift φ (trkH2_a N) N E k s (trkH2_sub hk z))
  set Flux : ℝ := trkH2_fluxAt φ (trkH2_a N) N E hk s ψ z
  -- The active P-D-E sum and the exterior force split.
  have hAB : A + B = ∑ j : Fin n, if k ≤ (j : ℕ) then
      inner ℝ (β j - E s (z j).1) (Gfun s (z j)) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : k ≤ (j : ℕ)
    · simp only [hj, ↓reduceIte]
      have hp := trkH2_pde_identity hB hs β z j
      linarith
    · simp [hj]
  have hforceExt := trkH2_force_exterior_sum hφ ha E N hk s Gfun z
  set cact : ℝ := ∑ j : Fin n, if k ≤ (j : ℕ) then
    inner ℝ (trkH2_c φ (trkH2_a N) N E (fun _ => z) s j) (Gfun s (z j)) else 0
  set aact : ℝ := ∑ j : Fin n, if k ≤ (j : ℕ) then
    ∑ i : Fin n, if i ≠ j then
      inner ℝ (trkH2_A φ (trkH2_a N) ((z j).1 - (z i).1)) (Gfun s (z j)) else 0
    else 0
  have hAB' : A + B = cact + (N : ℝ)⁻¹ * aact := by
    rw [hAB]
    simpa [cact, aact] using hforceExt
  -- The inactive `c` sum.
  have hinact_eq : (∑ j : Fin n, if ¬ k ≤ (j : ℕ) then
        inner ℝ (trkH2_c φ (trkH2_a N) N E (fun _ => z) s j) (Gfun s (z j)) else 0)
      = ∑ i : Fin k, inner ℝ (trkH2_c φ (trkH2_a N) N E (fun _ => z) s
          (Fin.castLE hk i)) (Gfun s (z (Fin.castLE hk i))) := by
    have h := trkH2_sum_inactive_eq_castLE hk
      (fun j : Fin n => inner ℝ (trkH2_c φ (trkH2_a N) N E (fun _ => z) s j) (Gfun s (z j)))
    simpa using h
  have hcall_split : call = cact +
      (∑ j : Fin n, if ¬ k ≤ (j : ℕ) then
        inner ℝ (trkH2_c φ (trkH2_a N) N E (fun _ => z) s j) (Gfun s (z j)) else 0) := by
    let cfun : Fin n → ℝ := fun j =>
      inner ℝ (trkH2_c φ (trkH2_a N) N E (fun _ => z) s j) (Gfun s (z j))
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun j : Fin n => k ≤ (j : ℕ)) cfun
    have hcall : call = ∑ j : Fin n, cfun j := rfl
    have hcact : cact = ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ (j : ℕ)),
        cfun j := by
      dsimp only [cact, cfun]
      rw [Finset.sum_filter]
    rw [hcall, ← h, hcact]
    congr 1
    rw [Finset.sum_filter]
  have hsource : trkH2_sourceAt φ N ν E k hk α Gfun s z =
      -α * (∑ j : Fin n, if ¬ k ≤ (j : ℕ) then
          inner ℝ (trkH2_c φ (trkH2_a N) N E (fun _ => z) s j) (Gfun s (z j)) else 0)
        + (α / (N : ℝ)) * aact + ν * α ^ 2 * C := by
    unfold trkH2_sourceAt
    rw [← hinact_eq]
  -- Every quantity is now a scalar atom; finish by pure algebra.
  rw [hsource]
  have hAB_final : A + B = cact + (N : ℝ)⁻¹ * aact := hAB'
  rw [hcall_split]
  linear_combination
    (ψ (trkH2_sub hk z) * Real.exp (α * trkH2_extPhi k u mfun t s z) * α) * hAB_final

end VPFPChaos.Tracking.H2
