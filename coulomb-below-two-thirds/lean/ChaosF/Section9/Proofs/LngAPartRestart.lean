module

public import ChaosF.Section9.Proofs.LngBMotion
public import ChaosF.Section3.Proofs.MeetProb

/-! # Restarting a reference trajectory at a physical state -/

@[expose] public section

namespace ChaosF.Proofs

open Set

private lemma lngA_part_restart_deriv {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : S3.Block N) (hD : S9.Physical D T pad f) (hpad : D.tf < pad)
    (i : Fin N) {s v : ℝ} (hs : s ∈ Icc 0 D.tf) (hv : v ∈ Icc 0 D.tf) :
    let Z := fun x => D.φ (D.t₀ + x) (D.t₀ + s) (D.γ s i)
    HasDerivAt Z ((Z v).2, E f (D.t₀ + v) (Z v).1) v := by
  have hh := hD.flow.deriv (D.t₀ + s) (lngB_shift_mem D hD hpad hs)
    (D.t₀ + v) (lngB_shift_mem D hD hpad hv) (D.γ s i)
  have hadd : HasDerivAt (fun x : ℝ => D.t₀ + x) 1 v := by
    simpa using (hasDerivAt_id v).const_add D.t₀
  simpa [Function.comp_def] using hh.scomp v hadd

lemma lngA_part_restart_vel {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (D : S3.Block N) (hD : S9.Physical D T pad f) (hf : ChaosData T pad Cf cf f)
    (hpad : D.tf < pad) (ht : D.tf ≤ 1) (i : Fin N) {u : ℝ} (hu : u ∈ Icc 0 D.tf)
    {A : ℝ} (hA : 0 ≤ A) (hdev : ∀ v ∈ Icc 0 u, ‖(D.γ v i).2 - (D.bar v i).2‖ ≤ A)
    {s : ℝ} (hs : s ∈ Icc 0 u) (v : ℝ) (hv : v ∈ Icc s u) :
    ‖(D.γ v i).2 - (D.φ (D.t₀+v) (D.t₀+s) (D.γ s i)).2‖ ≤ (1 + Real.exp (max 1 Cf)) * A := by
  let Z := fun x => D.φ (D.t₀+x) (D.t₀+s) (D.γ s i)
  have hsD : s ∈ Icc 0 D.tf := ⟨hs.1, hs.2.trans hu.2⟩
  have hsub : Icc s u ⊆ Icc 0 D.tf := Icc_subset_Icc hs.1 hu.2
  have hZs : Z s = D.γ s i :=
    hD.flow.self _ (lngB_shift_mem D hD hpad hsD) _
  have h0 : ‖Z s - D.bar s i‖ ≤ A := by
    rw [hZs, Prod.norm_def]
    exact max_le ((lngB_pos_le D hD hpad hsD i
      (fun x hx => hdev x ⟨hx.1, hx.2.trans hs.2⟩)).trans
      (mul_le_of_le_one_left hA (hsD.2.trans ht))) (hdev s hs)
  have hwin : Icc s (s + (u-s)) = Icc s u := by rw [show s + (u-s) = u by ring]
  have hgr := sp_gron Cf (u-s) A s Z (fun x => D.bar x i) (fun x => E f (D.t₀+x))
    (sub_nonneg.mpr hs.2)
    (fun x hx => lngA_part_restart_deriv D hD hpad i hsD (hsub (hwin ▸ hx)))
    (fun x hx => lngB_bar_deriv D hD hpad i (hsub (hwin ▸ hx)))
    (fun x hx => sp_E_lip T pad Cf cf f hf (D.t₀+x) (lngB_shift_mem D hD hpad (hsub (hwin ▸ hx))))
    h0 v (hwin.symm ▸ hv)
  have htime : u-s ≤ 1 := by linarith [hs.1, hu.2.trans ht]
  have he := Real.exp_le_exp.mpr (mul_le_of_le_one_right (zero_le_one.trans (le_max_left (1:ℝ) Cf)) htime)
  have hvZ : ‖(D.bar v i).2 - (Z v).2‖ ≤ A * Real.exp (max 1 Cf) := by
    rw [norm_sub_rev]
    exact (norm_snd_le (Z v - D.bar v i)).trans (hgr.trans (mul_le_mul_of_nonneg_left he hA))
  calc
    _ ≤ ‖(D.γ v i).2 - (D.bar v i).2‖ + ‖(D.bar v i).2 - (Z v).2‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ A + A * Real.exp (max 1 Cf) := add_le_add (hdev v ⟨hs.1.trans hv.1, hv.2⟩) hvZ
    _ = _ := by ring

theorem lngA_part_restart (T pad Cf cf : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {N : ℕ} {f : ℝ → Phase → ℝ} (D : S3.Block N),
      S9.Physical D T pad f → ChaosData T pad Cf cf f → D.tf < pad → D.tf ≤ 1 →
      ∀ i : Fin N, ∀ u ∈ Icc 0 D.tf, ∀ A : ℝ, 0 ≤ A →
      (∀ v ∈ Icc 0 u, ‖(D.γ v i).2 - (D.bar v i).2‖ ≤ A) →
      ∀ s ∈ Icc 0 u, let z := D.φ (D.t₀+u) (D.t₀+s) (D.γ s i)
      ‖(D.γ u i).1-z.1‖ ≤ (u-s)*(K*A) ∧ ‖(D.γ u i).2-z.2‖ ≤ K*A := by
  let K := 1 + Real.exp (max 1 Cf)
  refine ⟨K, le_add_of_nonneg_right (Real.exp_nonneg _), ?_⟩
  intro N f D hD hf hpad ht i u hu A hA hdev s hs
  let Z := fun x => D.φ (D.t₀+x) (D.t₀+s) (D.γ s i)
  change ‖(D.γ u i).1 - (Z u).1‖ ≤ (u-s)*(K*A) ∧ ‖(D.γ u i).2 - (Z u).2‖ ≤ K*A
  have hsub : Icc s u ⊆ Icc 0 D.tf := Icc_subset_Icc hs.1 hu.2
  have hsD : s ∈ Icc 0 D.tf := hsub ⟨le_rfl, hs.2⟩
  have hv := lngA_part_restart_vel D hD hf hpad ht i hu hA hdev hs
  refine ⟨?_, hv u ⟨hs.2, le_rfl⟩⟩
  have hd (x : ℝ) (hx : x ∈ Icc s u) :
      HasDerivWithinAt (fun y => (D.γ y i).1 - (Z y).1) ((D.γ x i).2 - (Z x).2) (Icc s u) x :=
    ((hD.system.position i (Finset.mem_univ _) x (hsub hx)).mono hsub).sub
      (((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x
        (lngA_part_restart_deriv D hD hpad i hsD (hsub hx))).hasDerivWithinAt)
  have hZs : Z s = D.γ s i := hD.flow.self _ (lngB_shift_mem D hD hpad hsD) _
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hv (convex_Icc s u)
    (show s ∈ Icc s u from ⟨le_rfl, hs.2⟩) (show u ∈ Icc s u from ⟨hs.2, le_rfl⟩)
  rw [hZs, sub_self, sub_zero, Real.norm_of_nonneg (sub_nonneg.mpr hs.2), mul_comm] at hmv
  exact hmv

end ChaosF.Proofs
