module

public import RieszChaos.ProofsB.VarConc.VarConcK4b
public import RieszChaos.ProofsB.VarConc.VarConcE

/-! # K4c: the chain bound at fixed `N` and time `t ≥ H` -/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction Topology

namespace RieszChaos.ProofsB

open RieszChaos

/-- The width `w_λ` of a law `μ`: the infimum of admissible radii. -/
noncomputable def concW {α : Type*} [MeasurableSpace α] (m : α → ℝ) (lam : ℝ)
    (Q : ℝ → Measure α) (s : ℝ) : ℝ :=
  sInf (concRadii m lam (Q s))

/-- The mesh points `min (θ + j H) t`, `j ∈ ℕ`. -/
noncomputable def concMesh (θ H t : ℝ) (j : ℕ) : ℝ := min (θ + (j : ℝ) * H) t

lemma concMesh_nonneg {θ H t : ℝ} (hH : 0 < H) (hθ : 0 ≤ θ) (ht : 0 ≤ t) (j : ℕ) :
    0 ≤ concMesh θ H t j := by
  unfold concMesh
  have : (0 : ℝ) ≤ (j : ℝ) * H := by positivity
  exact le_min (by linarith) ht

lemma concMesh_le (θ H t : ℝ) (j : ℕ) : concMesh θ H t j ≤ t :=
  min_le_right _ _

lemma concMesh_mono {θ H t : ℝ} (hH : 0 < H) (j : ℕ) :
    concMesh θ H t j ≤ concMesh θ H t (j + 1) := by
  unfold concMesh
  have h1 : (j : ℝ) * H ≤ ((j + 1 : ℕ) : ℝ) * H := by
    push_cast
    nlinarith
  exact min_le_min (by linarith) le_rfl

lemma concMesh_gap {θ H t : ℝ} (hH : 0 < H) (j : ℕ) :
    concMesh θ H t (j + 1) - concMesh θ H t j ≤ H := by
  unfold concMesh
  have e : θ + ((j + 1 : ℕ) : ℝ) * H = (θ + (j : ℝ) * H) + H := by push_cast; ring
  rw [e]
  have h1 : min ((θ + (j : ℝ) * H) + H) t - H ≤ min (θ + (j : ℝ) * H) t :=
    le_min (by linarith [min_le_left ((θ + (j : ℝ) * H) + H) t])
      (by linarith [min_le_right ((θ + (j : ℝ) * H) + H) t])
  linarith

/-- The core chain bound at fixed `N` and a time `t ≥ H`. The law `Q 0` (the particle law at
time `t` started at time `0`) has a first interval of mass at least `1 - lam - ηB`, and its
centre `c0` and radius `r0` satisfy `r0 + |c0 - ct| ≤ 3 (Bw + 2ζ + rK)`, where `ct` and `rK`
describe the terminal interval of the product law `G = Q t`. -/
lemma conc_core {α : Type*} [MeasurableSpace α] (m : α → ℝ) (hm : Measurable m)
    (hm1 : ∀ z, |m z| ≤ 1) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam < 1 / 4)
    (Q : ℝ → Measure α) [∀ s, IsProbabilityMeasure (Q s)]
    (G : Measure α) [IsProbabilityMeasure G] (ct rK : ℝ) (hrK : 0 ≤ rK)
    (hG : 1 - lam ≤ G.real {z | |m z - ct| ≤ rK})
    {t H ηB Bw ζ : ℝ} (hH : 0 < H) (ht0 : 0 ≤ t) (htH : H ≤ t)
    (hQt : Q t = G) (hηB : ηB ≤ 1 / 8)
    (hstep : ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ t → s' - s ≤ H →
      tvDistPaper (Q s) (Q s') ≤ ηB)
    (hgm : Measurable (fun s : ℝ => ENNReal.ofReal (concW m lam Q s)))
    (hI : ∫⁻ s in Ico 0 t, ENNReal.ofReal (concW m lam Q s) ≤ ENNReal.ofReal (H * Bw))
    (hBw : 0 ≤ Bw) (hζ : 0 < ζ) :
    ∃ c0 r0 : ℝ, 0 ≤ r0 ∧ r0 + |c0 - ct| ≤ 3 * (Bw + 2 * ζ + rK) ∧
      1 - lam - ηB ≤ (Q 0).real {z | |m z - c0| ≤ r0} := by
  classical
  -- mesh average (TeX: choice of the offset θ)
  have hfin : ∫⁻ s in Ico 0 t, ENNReal.ofReal (concW m lam Q s) ≠ ⊤ :=
    (lt_of_le_of_lt hI ENNReal.ofReal_lt_top).ne
  obtain ⟨θ, hθ, hsum⟩ := conc_exists_small (g := fun s => ENNReal.ofReal (concW m lam Q s))
    hgm hH ht0 ⌈t / H⌉₊ (by
      have h := Nat.le_ceil (t / H)
      have := (div_le_iff₀ hH).1 h
      linarith) hfin (δ := ENNReal.ofReal ζ) (ENNReal.ofReal_pos.2 hζ).ne'
  have hθ0 : 0 ≤ θ := hθ.1
  have hθH : θ < H := hθ.2
  have hdiv := conc_ennreal_div_step hH hBw hI
  have hsum' : ∑ j ∈ Finset.range ⌈t / H⌉₊,
      concCut (fun s => ENNReal.ofReal (concW m lam Q s)) t (θ + (j : ℝ) * H)
      ≤ ENNReal.ofReal Bw + ENNReal.ofReal ζ := hsum.trans (by gcongr)
  -- number of mesh points before `t`
  obtain ⟨K, hK_def⟩ : ∃ K : ℕ, K = ⌈(t - θ) / H⌉₊ := ⟨_, rfl⟩
  have hKM : K ≤ ⌈t / H⌉₊ := by
    rw [hK_def]
    apply Nat.ceil_mono
    apply div_le_div_of_nonneg_right _ hH.le
    linarith
  have hK1 : 1 ≤ K := by
    have hpos : 0 < (t - θ) / H := div_pos (by linarith) hH
    have h := Nat.le_ceil ((t - θ) / H)
    rw [← hK_def] at h
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · rw [h0] at h
      simp at h
      linarith
    · exact h0
  have hKt : t ≤ θ + (K : ℝ) * H := by
    have h := Nat.le_ceil ((t - θ) / H)
    rw [← hK_def] at h
    have := (div_le_iff₀ hH).1 h
    linarith
  have hjK : ∀ j : ℕ, j < K → θ + (j : ℝ) * H < t := by
    intro j hj
    have h : (j : ℝ) < (t - θ) / H := by
      have := (Nat.lt_ceil (a := (t - θ) / H) (n := j)).1 (by rw [← hK_def]; exact hj)
      exact this
    have := (lt_div_iff₀ hH).1 h
    linarith
  -- the mesh and its widths
  have hsK : concMesh θ H t K = t := by
    unfold concMesh
    exact min_eq_right (by linarith)
  have hsj : ∀ j, j < K → concMesh θ H t j = θ + (j : ℝ) * H := by
    intro j hj
    unfold concMesh
    exact min_eq_left (hjK j hj).le
  have hs0 : concMesh θ H t 0 = θ := by
    rw [hsj 0 (by omega)]; simp
  have hsnn := concMesh_nonneg hH hθ0 ht0
  have hsle := concMesh_le θ H t
  have hsmono := concMesh_mono (θ := θ) (t := t) hH
  have hsgap := concMesh_gap (θ := θ) (t := t) hH
  set M : ℕ := ⌈t / H⌉₊ with hM_def
  have hKM' : (K : ℝ) ≤ (M : ℝ) + 1 := by
    have : K ≤ M + 1 := by omega
    exact_mod_cast this
  set σ : ℝ := ζ / ((M : ℝ) + 1) with hσ_def
  have hσ : 0 < σ := by positivity
  have hslack : ∀ j : ℕ, ∃ c r : ℝ, 0 ≤ r ∧ r < concW m lam Q (concMesh θ H t j) + σ ∧
      1 - lam ≤ (Q (concMesh θ H t j)).real {z | |m z - c| ≤ r} := by
    intro j
    obtain ⟨c, r, hr0, hrlt, hmass⟩ :=
      conc_radii_slack m hm1 lam hlam0 (Q (concMesh θ H t j)) hσ
    exact ⟨c, r, hr0, hrlt, hmass⟩
  choose c' r' hr0 hrlt hmass' using hslack
  -- the chain, with the terminal interval at index `K`
  let cc : ℕ → ℝ := fun j => if j = K then ct else c' j
  let rr : ℕ → ℝ := fun j => if j = K then rK else r' j
  have hrr0 : ∀ j, 0 ≤ rr j := by
    intro j
    by_cases hj : j = K
    · simp only [rr, if_pos hj]; exact hrK
    · simp only [rr, if_neg hj]; exact hr0 j
  have hK_ne : (0 : ℕ) ≠ K := by omega
  have hcc0 : cc 0 = c' 0 := by simp only [cc, if_neg hK_ne]
  have hrr0' : rr 0 = r' 0 := by simp only [rr, if_neg hK_ne]
  have hccK : cc K = ct := by simp only [cc, if_pos rfl]
  have hrrK : rr K = rK := by simp only [rr, if_pos rfl]
  have hchain_tv : ∀ j < K, tvDistPaper (Q (concMesh θ H t j)) (Q (concMesh θ H t (j + 1)))
      ≤ 1 / 8 := by
    intro j _
    exact (hstep _ _ (hsnn j) (hsmono j) (hsle (j + 1)) (hsgap j)).trans hηB
  have hchain_mass : ∀ j ≤ K, 1 - lam ≤
      (Q (concMesh θ H t j)).real {z | |m z - cc j| ≤ rr j} := by
    intro j hj
    by_cases hjK : j = K
    · subst hjK
      rw [hsK, hQt, hccK, hrrK]
      exact hG
    · simp only [cc, rr, if_neg hjK]
      exact hmass' j
  haveI : ∀ j : ℕ, IsProbabilityMeasure (Q (concMesh θ H t j)) := fun j => inferInstance
  have hchain := conc_chain m hm lam hlam (fun j => Q (concMesh θ H t j)) cc rr K
    hchain_tv hchain_mass
  -- estimates on the radii
  have hR := conc_sum_radii rr hrr0 K
  have hRsucc : ∑ j ∈ Finset.range (K + 1), rr j = ∑ j ∈ Finset.range K, rr j + rK := by
    rw [Finset.sum_range_succ, hrrK]
  have hA : ∑ j ∈ Finset.range K, rr j ≤ ∑ j ∈ Finset.range K, (concW m lam Q (concMesh θ H t j) + σ) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hjK : j < K := Finset.mem_range.1 hj
    simp only [rr, if_neg (show j ≠ K by omega)]
    exact (hrlt j).le
  have hA2 : ∑ j ∈ Finset.range K, (concW m lam Q (concMesh θ H t j) + σ)
      = ∑ j ∈ Finset.range K, concW m lam Q (concMesh θ H t j) + K * σ := by
    rw [Finset.sum_add_distrib]; simp
  have hWnn : ∀ j, 0 ≤ concW m lam Q (concMesh θ H t j) := fun j =>
    conc_radii_sInf_nonneg m lam (Q (concMesh θ H t j))
  have hW : ∑ j ∈ Finset.range K, concW m lam Q (concMesh θ H t j) ≤ Bw + ζ := by
    have e1 : ∑ j ∈ Finset.range K, ENNReal.ofReal (concW m lam Q (concMesh θ H t j))
        = ∑ j ∈ Finset.range K,
          concCut (fun s => ENNReal.ofReal (concW m lam Q s)) t (θ + (j : ℝ) * H) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < K := Finset.mem_range.1 hj
      unfold concCut
      rw [if_pos (hjK j hjlt), hsj j hjlt]
    have e2 : ∑ j ∈ Finset.range K,
          concCut (fun s => ENNReal.ofReal (concW m lam Q s)) t (θ + (j : ℝ) * H)
        ≤ ∑ j ∈ Finset.range M,
          concCut (fun s => ENNReal.ofReal (concW m lam Q s)) t (θ + (j : ℝ) * H) :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hKM)
    have e3 : ENNReal.ofReal (∑ j ∈ Finset.range K, concW m lam Q (concMesh θ H t j))
        = ∑ j ∈ Finset.range K, ENNReal.ofReal (concW m lam Q (concMesh θ H t j)) :=
      ENNReal.ofReal_sum_of_nonneg fun j _ => hWnn j
    have e4 : ENNReal.ofReal (Bw + ζ) = ENNReal.ofReal Bw + ENNReal.ofReal ζ :=
      ENNReal.ofReal_add hBw hζ.le
    refine (ENNReal.ofReal_le_ofReal_iff (by linarith : (0 : ℝ) ≤ Bw + ζ)).1 ?_
    rw [e3, e4, e1]
    exact e2.trans hsum'
  have hKσ : (K : ℝ) * σ ≤ ζ := by
    have h1 : (K : ℝ) * σ ≤ ((M : ℝ) + 1) * σ := mul_le_mul_of_nonneg_right hKM' hσ.le
    have h2 : ((M : ℝ) + 1) * σ = ζ := by
      rw [hσ_def]; field_simp
    linarith
  have hRbound : ∑ j ∈ Finset.range (K + 1), rr j ≤ Bw + 2 * ζ + rK := by
    rw [hRsucc]
    linarith [hA, hA2, hW, hKσ]
  have hr0le : rr 0 ≤ ∑ j ∈ Finset.range (K + 1), rr j :=
    conc_single_le_sum rr hrr0 0 K (Nat.zero_le _)
  have hcen : |cc 0 - ct| ≤ 2 * ∑ j ∈ Finset.range (K + 1), rr j := by
    rw [hccK] at hchain
    linarith [hR]
  refine ⟨cc 0, rr 0, hrr0 0, ?_, ?_⟩
  · linarith [hr0le, hcen, hRbound]
  · simp only [hcc0, hrr0']
    have hs0' := hmass' 0
    rw [hs0] at hs0'
    have htv0 := hstep 0 θ le_rfl hθ0 (by linarith) (by linarith)
    have hmeas : MeasurableSet {z : α | |m z - c' 0| ≤ r' 0} :=
      measurableSet_le ((hm.sub_const _).abs) measurable_const
    have habs := abs_measureReal_sub_le_tvDistPaper (Q 0) (Q θ) _ hmeas
    have h := (abs_le.1 (habs.trans htv0)).1
    linarith

end RieszChaos.ProofsB
