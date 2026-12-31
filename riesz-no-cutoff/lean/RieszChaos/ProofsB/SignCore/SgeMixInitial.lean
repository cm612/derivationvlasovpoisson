module

public import RieszChaos.ProofsB.Cut.CutMicroRows

/-! # Initial relative derivatives of the cut mixture -/

@[expose] public section

open Set
open scoped ContDiff

namespace RieszChaos.ProofsB

private noncomputable def sgeMixEta (N : ℕ) : ℝ :=
  min (1/2 : ℝ) ((N : ℝ)^(-2 : ℝ))

private theorem sge_mix_comb_norm {u v : Phase → ℝ} {n : ℕ} (hu : ContDiff ℝ (n : WithTop ℕ∞) u)
    (hv : ContDiff ℝ (n : WithTop ℕ∞) v) (a b : ℝ) (z : Phase) :
    ‖iteratedFDeriv ℝ n (fun w => a * u w + b * v w) z‖ ≤
      |a| * ‖iteratedFDeriv ℝ n u z‖ + |b| * ‖iteratedFDeriv ℝ n v z‖ := by
  have e : (fun w => a * u w + b * v w) = (a • u) + (b • v) := by
    funext w
    simp [smul_eq_mul]
  have hadd : iteratedFDeriv ℝ n (a • u + b • v) z =
      iteratedFDeriv ℝ n (a • u) z + iteratedFDeriv ℝ n (b • v) z :=
    iteratedFDeriv_add_apply (hu.const_smul a).contDiffAt (hv.const_smul b).contDiffAt
  rw [e, hadd, iteratedFDeriv_const_smul_apply hu.contDiffAt,
    iteratedFDeriv_const_smul_apply hv.contDiffAt]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

private theorem sge_mix_rpow {A G F η lam Cd : ℝ} (hA : 0 ≤ A) (hG : 0 < G) (hη : 0 < η)
    (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) (hCd : 0 ≤ Cd) (hAle : A ≤ Cd * G ^ 2)
    (hAF : A ≤ 2 * F) (hFG : η * G ≤ F) :
    A ^ (1 - lam) ≤ 2 * Cd ^ lam * η ^ (-(2 * lam)) * F := by
  have hF : 0 < F := lt_of_lt_of_le (mul_pos hη hG) hFG
  have hnn : 0 ≤ 2 * Cd ^ lam * η ^ (-(2 * lam)) * F :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hCd _))
      (Real.rpow_nonneg hη.le _)) hF.le
  rcases hA.eq_or_lt with hA0 | hApos
  · rw [← hA0, Real.zero_rpow (by linarith)]
    exact hnn
  have hsplit : A ^ (1 - lam) = A ^ (1 - 2 * lam) * A ^ lam := by
    rw [← Real.rpow_add hApos]
    congr 1
    ring
  have h1 : A ^ (1 - 2 * lam) ≤ 2 * F ^ (1 - 2 * lam) := by
    have h1' : A ^ (1 - 2 * lam) ≤ (2 * F) ^ (1 - 2 * lam) :=
      Real.rpow_le_rpow hA hAF (by linarith)
    rw [Real.mul_rpow (by norm_num) hF.le] at h1'
    have h2' : (2 : ℝ) ^ (1 - 2 * lam) ≤ 2 := by
      calc (2 : ℝ) ^ (1 - 2 * lam) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    calc A ^ (1 - 2 * lam) ≤ 2 ^ (1 - 2 * lam) * F ^ (1 - 2 * lam) := h1'
      _ ≤ 2 * F ^ (1 - 2 * lam) := mul_le_mul_of_nonneg_right h2' (Real.rpow_nonneg hF.le _)
  have h2 : A ^ lam ≤ Cd ^ lam * G ^ (2 * lam) := by
    have h2' : A ^ lam ≤ (Cd * G ^ 2) ^ lam := Real.rpow_le_rpow hA hAle hlam0.le
    rw [Real.mul_rpow hCd (sq_nonneg G)] at h2'
    have hG2 : (G ^ 2) ^ lam = G ^ (2 * lam) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hG.le]
      norm_num
    rw [hG2] at h2'
    exact h2'
  have h3 : F ^ (1 - 2 * lam) = F * F ^ (-(2 * lam)) := by
    rw [show (1 - 2 * lam) = 1 + (-(2 * lam)) by ring, Real.rpow_add hF, Real.rpow_one]
  have h4 : F ^ (-(2 * lam)) ≤ (η * G) ^ (-(2 * lam)) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hη hG) hFG (by linarith)
  have h5 : (η * G) ^ (-(2 * lam)) = η ^ (-(2 * lam)) * G ^ (-(2 * lam)) :=
    Real.mul_rpow hη.le hG.le
  have h6 : G ^ (-(2 * lam)) * G ^ (2 * lam) = 1 := by
    rw [← Real.rpow_add hG]
    simp
  have h4' : F ^ (-(2 * lam)) ≤ η ^ (-(2 * lam)) * G ^ (-(2 * lam)) := h4.trans_eq h5
  calc A ^ (1 - lam) = A ^ (1 - 2 * lam) * A ^ lam := hsplit
    _ ≤ (2 * F ^ (1 - 2 * lam)) * (Cd ^ lam * G ^ (2 * lam)) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hA _) (by positivity)
    _ = 2 * Cd ^ lam * (F * F ^ (-(2 * lam))) * G ^ (2 * lam) := by rw [h3]; ring
    _ ≤ 2 * Cd ^ lam * (F * (η ^ (-(2 * lam)) * G ^ (-(2 * lam)))) * G ^ (2 * lam) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hG.le _)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left h4' hF.le
    _ = 2 * Cd ^ lam * η ^ (-(2 * lam)) * F * (G ^ (-(2 * lam)) * G ^ (2 * lam)) := by ring
    _ = 2 * Cd ^ lam * η ^ (-(2 * lam)) * F := by rw [h6, mul_one]

private theorem sge_mix_eta_cost {N : ℕ} (hN : 1 ≤ N) {l : ℝ} (hl : 0 < l) :
    sgeMixEta N ^ (-(2*l)) ≤ (1/2 : ℝ)^(-(2*l)) * (N : ℝ)^(4*l) := by
  unfold sgeMixEta
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N : ℝ) := by linarith
  have h : (1/2 : ℝ) * (N : ℝ)^(-2 : ℝ) ≤ sgeMixEta N := by
    refine le_min (mul_le_of_le_one_right (by norm_num) ?_)
      (mul_le_of_le_one_left (by positivity) (by norm_num))
    exact Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith : -(2*l) ≤ 0)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hp.le,
    show (-2 : ℝ) * -(2*l) = 4*l by ring]

theorem sge_mix_initial (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (J : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    (∀ N : ℕ, 1 ≤ N → (∀ z, 0 < D.F N 0 z) ∧ ContDiff ℝ ∞ (D.F N 0)) ∧
    ∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℕ, 1 ≤ N → ∀ z, ∀ i : ℕ, 1 ≤ i → i ≤ J →
      ‖iteratedFDeriv ℝ i (D.F N 0) z‖ ≤ B * (N : ℝ)^κ * D.F N 0 z := by
  obtain ⟨G, hG, hGs, _, _, _, hGjet, ⟨Cd, hCd⟩, hmix⟩ := hm.mixture
  have h0 : (0 : ℝ) ∈ profileTimeInterval D.T := ⟨le_rfl, by linarith [D.hT]⟩
  have hg := hm.nonnegative 0 h0
  have hgs := hm.schwartz.contDiff 0 h0
  have hCd0 : 0 ≤ Cd := nonneg_of_mul_nonneg_left
    ((hg 0).trans (hCd 0)) (pow_pos (hG 0) 2)
  have hη (N : ℕ) (hN : 1 ≤ N) : 0 < sgeMixEta N := by
    have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    unfold sgeMixEta
    positivity
  have hη' (N : ℕ) : sgeMixEta N ≤ 1/2 := min_le_left _ _
  have hEq (N : ℕ) : D.F N 0 =
      fun z => (1 - sgeMixEta N) * D.g 0 z + sgeMixEta N * G z := by
    funext z
    have e := hmix N 0 z h0
    rw [D.flow.characteristic.identity 0 h0 z] at e
    exact e
  have hGle (N : ℕ) (z : Phase) : sgeMixEta N * G z ≤ D.F N 0 z := by
    rw [hEq]
    have h := mul_nonneg (show 0 ≤ 1 - sgeMixEta N by linarith [hη' N]) (hg z)
    linarith
  have hF (N : ℕ) (hN : 1 ≤ N) (z : Phase) : 0 < D.F N 0 z :=
    (mul_pos (hη N hN) (hG z)).trans_le (hGle N z)
  refine ⟨fun N hN => ⟨hF N hN, ?_⟩, ?_⟩
  · rw [hEq]
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (hgs.const_smul (1 - sgeMixEta N)).add (hGs.const_smul (sgeMixEta N))
  let l := min (κ/4) (1/4 : ℝ)
  have hl : 0 < l := lt_min (by positivity) (by norm_num)
  have hlu : l < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  have hlκ : 4*l ≤ κ := by
    have h : l ≤ κ/4 := min_le_left _ _
    linarith
  have hEach (i : ℕ) (hi : 0 < i) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 1 ≤ N → ∀ z,
        ‖iteratedFDeriv ℝ i (D.F N 0) z‖ ≤ C * (N : ℝ)^κ * D.F N 0 z := by
    obtain ⟨Cf, hCf0, hCf⟩ := hm.flat i hi l ⟨hl, by linarith⟩
    obtain ⟨CG, hCG⟩ := hGjet i
    have hCG0 : 0 ≤ CG := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hCG 0)) (hG 0)
    let C0 := 2 * Cf * Cd^l + CG
    have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
    refine ⟨C0 * (1/2 : ℝ)^(-(2*l)), by positivity, fun N hN z => ?_⟩
    let η := sgeMixEta N
    have hη0 : 0 < η := hη N hN
    have hη1 : η ≤ 1/2 := hη' N
    have hηn : 0 ≤ 1 - η := by linarith
    have hAF : D.g 0 z ≤ 2 * D.F N 0 z := by
      rw [hEq]
      change D.g 0 z ≤ 2 * ((1 - η) * D.g 0 z + η * G z)
      nlinarith [mul_nonneg (show 0 ≤ 1 - 2*η by linarith) (hg z),
        mul_nonneg hη0.le (hG z).le]
    have hpow := sge_mix_rpow (hg z) (hG z) hη0 hl hlu hCd0 (hCd z) hAF (hGle N z)
    have hηpow : 1 ≤ η ^ (-(2*l)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη0 (by linarith) (by linarith)
    have hcomb := sge_mix_comb_norm (hgs.of_le (by simp) : ContDiff ℝ (i : WithTop ℕ∞) (D.g 0))
      (hGs.of_le (by simp)) (1 - η) η z
    rw [abs_of_nonneg hηn, abs_of_nonneg hη0.le] at hcomb
    have hbound : ‖iteratedFDeriv ℝ i (D.F N 0) z‖ ≤ C0 * η ^ (-(2*l)) * D.F N 0 z := by
      have e : D.F N 0 = fun w => (1 - η) * D.g 0 w + η * G w := hEq N
      rw [← e] at hcomb
      have hx := ((mul_le_of_le_one_left (norm_nonneg (iteratedFDeriv ℝ i (D.g 0) z))
        (show 1 - η ≤ 1 by linarith)).trans (hCf z)).trans (mul_le_mul_of_nonneg_left hpow hCf0)
      have hy : η * ‖iteratedFDeriv ℝ i G z‖ ≤ CG * (η * G z) :=
        (mul_le_mul_of_nonneg_left (hCG z) hη0.le).trans_eq (by ring)
      have hy' := mul_le_mul_of_nonneg_left ((hGle N z).trans
        (le_mul_of_one_le_left (hF N hN z).le hηpow)) hCG0
      dsimp only [C0]
      nlinarith
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have he := (sge_mix_eta_cost hN hl).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn hlκ) (by positivity))
    refine hbound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC0) (hF N hN z).le |>.trans_eq ?_)
    ring
  induction J with
  | zero => exact ⟨1, le_rfl, fun _ _ _ _ hi hiJ => False.elim (by omega)⟩
  | succ J ih =>
    obtain ⟨B, hB, hBjet⟩ := ih
    obtain ⟨C, _, hCjet⟩ := hEach (J+1) (by omega)
    refine ⟨max B C, hB.trans (le_max_left _ _), fun N hN z i hi hiJ => ?_⟩
    have lift {A : ℝ} (hA : A ≤ max B C) : A * (N : ℝ)^κ * D.F N 0 z ≤
        max B C * (N : ℝ)^κ * D.F N 0 z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (by positivity)) (hF N hN z).le
    by_cases h : i ≤ J
    · exact (hBjet N hN z i hi h).trans (lift (le_max_left _ _))
    · obtain rfl : i = J + 1 := by omega
      exact (hCjet N hN z).trans (lift (le_max_right _ _))

#print axioms sgeMixEta
#print axioms sge_mix_comb_norm
#print axioms sge_mix_rpow
#print axioms sge_mix_eta_cost
#print axioms sge_mix_initial

end RieszChaos.ProofsB
