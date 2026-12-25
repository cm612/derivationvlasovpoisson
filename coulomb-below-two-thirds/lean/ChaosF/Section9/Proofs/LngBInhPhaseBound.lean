module

public import ChaosF.Section3.WorkUnif
public import ChaosF.Section9.Proofs.LngBInhBox

/-! # Part F, Section 9: a maximal separated family of phase centres (L10204–10272) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eW)
open S9 Set Classical

/-- A family of phase centres of the prefix `(n, t)`. -/
def lngB_inh_phase_fam {N : ℕ} (D : Block N) (H : Entries N) (n : ℕ) (t : ℝ) (n' : ℕ) (c : Fin n' → Phase)
    (τ : Fin n' → ℝ) (i : Fin n' → Fin N) : Prop :=
  (∀ α, τ α ∈ Icc 0 t) ∧ (∀ α, i α ∈ before D H n ∧ entry D H (i α) ≤ τ α) ∧
  (∀ α, c α = Sparse.mark (sc xT N) 0 (τ α) (D.γ (τ α) (i α))) ∧
  (∀ α, ∀ l ∈ before D H n, entry D H l ≤ τ α → 300 * sc eW N < ‖c α - Sparse.mark (sc xT N) 0 0 (D.γ 0 l)‖) ∧
  (∀ α β, α ≠ β → 300 * sc eW N ≤ ‖c α - c β‖)

/-- There is a family of phase centres of size `n'`. -/
def lngB_inh_phase_sizes {N : ℕ} (D : Block N) (H : Entries N) (n : ℕ) (t : ℝ) (n' : ℕ) : Prop :=
  ∃ (c : Fin n' → Phase) (τ : Fin n' → ℝ) (i : Fin n' → Fin N), lngB_inh_phase_fam D H n t n' c τ i

/-- A sub-family (the first `n₁` indices of a family of size `n₂`). -/
lemma lngB_inh_phase_restrict {N : ℕ} {D : Block N} {H : Entries N} {n : ℕ} {t : ℝ} {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    {c : Fin n₂ → Phase} {τ : Fin n₂ → ℝ} {i : Fin n₂ → Fin N} (hf : lngB_inh_phase_fam D H n t n₂ c τ i) :
    lngB_inh_phase_fam D H n t n₁ (fun α => c (Fin.castLE h α)) (fun α => τ (Fin.castLE h α))
      (fun α => i (Fin.castLE h α)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  refine ⟨fun α => h1 _, fun α => h2 _, fun α => h3 _, fun α => h4 _, fun α β hab => h5 _ _ ?_⟩
  intro heq
  apply hab
  apply Fin.ext
  have := congrArg Fin.val heq
  simpa [Fin.castLE] using this

lemma lngB_inh_phase_norm {N : ℕ} (hN : 2 ≤ N) (u : ℝ) (hu : 0 ≤ u)
    (hu' : u ≤ 2 * sc xT N) (z : Phase) (hz : ‖z‖ ≤ (N : ℝ) ^ (3 : ℝ)) :
    ‖Sparse.mark (sc xT N) 0 u z‖ ≤ (N : ℝ) ^ 5 := by
  have hn₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : (1 : ℝ) ≤ N := by linarith
  have hH : 0 < sc xT N := lp_sc_pos hn₂ xT
  have hInv : (sc xT N)⁻¹ ≤ (N : ℝ) := by
    unfold sc
    rw [← Real.rpow_neg (zero_le_one.trans hn)]
    exact (Real.rpow_le_rpow_of_exponent_le hn (show -xT ≤ 1 by norm_num [xT, eta])).trans_eq
      (Real.rpow_one _)
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hz
  have hpos := (norm_fst_le z).trans hz
  have hvel := (norm_snd_le z).trans hz
  unfold Sparse.mark
  rw [Prod.norm_def, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hH.le)]
  refine max_le ?_ (hvel.trans (pow_le_pow_right₀ hn (by decide)))
  have hh : (N : ℝ) + 2 ≤ (N : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn₂) (show 0 ≤ (N : ℝ) + 1 by positivity)]
  calc
    _ ≤ (sc xT N)⁻¹ * ((N : ℝ) ^ 3 + u * (N : ℝ) ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hH.le)
      refine (norm_sub_le _ _).trans (add_le_add hpos ?_)
      rw [norm_smul, Real.norm_of_nonneg hu]
      exact mul_le_mul_of_nonneg_left hvel hu
    _ ≤ (sc xT N)⁻¹ * ((N : ℝ) ^ 3 + (2 * sc xT N) * (N : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hu' (by positivity)))
        (inv_nonneg.mpr hH.le)
    _ = ((sc xT N)⁻¹ + 2) * (N : ℝ) ^ 3 := by field_simp [hH.ne']
    _ ≤ ((N : ℝ) ^ 2) * (N : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right ((add_le_add hInv le_rfl).trans hh) (by positivity)
    _ = _ := by ring

theorem lngB_inh_phase_bound (_hB : Work.ScoreBumpsUnif) (ζ : ℝ → ℝ) (_hζ : Cutoff ζ)
    (T pad Cf cf : ℝ) (r : RunConst) (_hr : r.Pos)
    (hclaim : ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs →
      ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (R' : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
        Over pad Cf cf r E R' Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
        ∀ (n' : ℕ) (c : Fin n' → Phase) (τ : Fin n' → ℝ) (i : Fin n' → Fin N), (n' : ℝ) ≤ D.k →
          (∀ α, τ α ∈ Icc 0 t) → (∀ α, i α ∈ before D H n ∧ entry D H (i α) ≤ τ α) →
          (∀ α, c α = Sparse.mark (sc xT N) 0 (τ α) (D.γ (τ α) (i α))) →
          (∀ α, ∀ l ∈ before D H n, entry D H l ≤ τ α → 300 * sc eW N < ‖c α - Sparse.mark (sc xT N) 0 0 (D.γ 0 l)‖) →
          (∀ α β, α ≠ β → 300 * sc eW N ≤ ‖c α - c β‖) → (n' : ℝ) ≤ (N : ℝ) ^ (-c₂) * D.k) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs →
      ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (R' : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
        Over pad Cf cf r E R' Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
          ∃ Q : Finset Phase, (Q.card : ℝ) ≤ (N : ℝ) ^ (-c₂) * D.k ∧
            (∀ q ∈ Q, ‖q‖ ≤ (N : ℝ) ^ m) ∧ ∀ u ∈ Icc 0 t, ∀ i ∈ before D H n, entry D H i ≤ u →
              let z := Sparse.mark (sc xT N) 0 u (D.γ u i)
              (∃ q ∈ Q, ‖z - q‖ ≤ 300 * sc eW N) ∨
              ∃ l ∈ before D H n, entry D H l ≤ u ∧
                ‖z - Sparse.mark (sc xT N) 0 0 (D.γ 0 l)‖ ≤ 300 * sc eW N := by
  obtain ⟨m₁, κ₀, hκ, hclaim⟩ := hclaim
  refine ⟨m₁, κ₀, hκ, ?_⟩
  intro P hP Cs hCs
  obtain ⟨c₂, hc₂, Nc, hcl⟩ := hclaim P hP Cs hCs
  obtain ⟨N₃, hN₃⟩ := lp_absorb 3 c₂ hc₂
  obtain ⟨Nb, hNb⟩ := lngB_inh_box
  refine ⟨c₂, hc₂, 5, Nc + N₃ + Nb, ?_⟩
  intro E hζE hTE N hN hN2 R' Z te g D hov hR' H hH n t hP
  have hNx : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by linarith
  have hcl' := hcl E hζE hTE N (by omega) hN2 R' Z te g D hov hR' H hH n t hP
  have hbox_all := hNb N (by omega) hN2 D P hR'
  have hk1 : (1 : ℝ) ≤ D.k := by
    refine le_trans ?_ hR'.k_low
    unfold likelihoodScale
    exact Real.one_le_rpow hNx (by unfold eta; norm_num)
  have hk0 : 0 ≤ D.k := by linarith
  have hx : (N : ℝ) ^ (-c₂) * (N : ℝ) ^ c₂ = 1 := by
    rw [← Real.rpow_add hNpos]; simp
  -- every family has at most `N^(-c₂) k` elements
  have hF1 : ∀ n' (c : Fin n' → Phase) (τ : Fin n' → ℝ) (i : Fin n' → Fin N),
      lngB_inh_phase_fam D H n t n' c τ i → (n' : ℝ) ≤ (N : ℝ) ^ (-c₂) * D.k := by
    intro n' c τ i hf
    by_cases hk : (n' : ℝ) ≤ D.k
    · exact hcl' n' c τ i hk hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
    · exfalso
      have hn1le : ((⌊D.k⌋₊ : ℕ) : ℝ) ≤ D.k := Nat.floor_le hk0
      have hlt : ⌊D.k⌋₊ < n' := by
        have : ((⌊D.k⌋₊ : ℕ) : ℝ) < n' := lt_of_le_of_lt hn1le (not_le.1 hk)
        exact_mod_cast this
      have hr := lngB_inh_phase_restrict hlt.le hf
      have hr' := hcl' ⌊D.k⌋₊ _ _ _ (hn1le) hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2
      have h1 : 1 ≤ ⌊D.k⌋₊ := Nat.le_floor (by exact_mod_cast hk1)
      have h1' : (1 : ℝ) ≤ ((⌊D.k⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
      have hkl := Nat.lt_floor_add_one D.k
      have hx0 : 0 ≤ (N : ℝ) ^ (-c₂) := Real.rpow_nonneg hNpos.le _
      have hy3 : 3 ≤ (N : ℝ) ^ c₂ := hN₃ N (by omega)
      have hx3 : 3 * (N : ℝ) ^ (-c₂) ≤ 1 := by nlinarith
      nlinarith
  -- the sizes of families form a bounded nonempty set of naturals
  have hbdd : ∀ n', lngB_inh_phase_sizes D H n t n' → n' ≤ ⌊D.k⌋₊ := by
    rintro n' ⟨c, τ, i, hf⟩
    apply Nat.le_floor
    have h1 := hF1 n' c τ i hf
    have hx0 : 0 ≤ (N : ℝ) ^ (-c₂) := Real.rpow_nonneg hNpos.le _
    have hx1 : (N : ℝ) ^ (-c₂) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNx (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hx1 hk0]
  have hBdd : BddAbove {n' : ℕ | lngB_inh_phase_sizes D H n t n'} := ⟨⌊D.k⌋₊, fun n' hn' => hbdd n' hn'⟩
  have hne : {n' : ℕ | lngB_inh_phase_sizes D H n t n'}.Nonempty := by
    refine ⟨0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, ?_⟩
    exact ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = sSup {n' : ℕ | lngB_inh_phase_sizes D H n t n'} := ⟨_, rfl⟩
  have hMmem : lngB_inh_phase_sizes D H n t M := by rw [hMdef]; exact Nat.sSup_mem hne hBdd
  have hleM : ∀ n', lngB_inh_phase_sizes D H n t n' → n' ≤ M := fun n' hn' => by
    rw [hMdef]; exact le_csSup hBdd hn'
  obtain ⟨c, τ, i, hfam⟩ := hMmem
  obtain ⟨hτI, hiI, hcI, hfarI, hsepI⟩ := hfam
  have hMk := hF1 M c τ i ⟨hτI, hiI, hcI, hfarI, hsepI⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset Phase, Q = Finset.univ.image c := ⟨_, rfl⟩
  have hQcard : (Q.card : ℝ) ≤ (N : ℝ) ^ (-c₂) * D.k := by
    have h1 : Q.card ≤ M := by
      rw [hQ]
      calc (Finset.univ.image c).card ≤ (Finset.univ : Finset (Fin M)).card :=
            Finset.card_image_le
        _ = M := by simp
    exact le_trans (by exact_mod_cast h1) hMk
  have hQnorm : ∀ q ∈ Q, ‖q‖ ≤ (N : ℝ) ^ 5 := by
    intro q hq
    rw [hQ, Finset.mem_image] at hq
    obtain ⟨α, -, rfl⟩ := hq
    rw [hcI α]
    have hb := hbox_all (i α) (τ α) (Icc_subset_Icc_right hP.1.2.2.1 (hτI α))
    have hu := (hτI α).2.trans (hP.1.2.2.1.trans hR'.physical.range.2)
    exact lngB_inh_phase_norm hN2 (τ α) (hτI α).1 hu (D.γ (τ α) (i α)) hb
  have hmemQ : ∀ α : Fin M, c α ∈ Q := fun α => by
    rw [hQ]; exact Finset.mem_image.2 ⟨α, Finset.mem_univ _, rfl⟩
  refine ⟨Q, hQcard, hQnorm, ?_⟩
  intro u hu j hj hej
  dsimp only
  by_contra hcon
  push Not at hcon
  obtain ⟨hcq, hcl2⟩ := hcon
  have hnew : lngB_inh_phase_sizes D H n t (M + 1) := by
    refine ⟨Fin.snoc (α := fun _ => Phase) c (Sparse.mark (sc xT N) 0 u (D.γ u j)),
      Fin.snoc (α := fun _ => ℝ) τ u, Fin.snoc (α := fun _ => Fin N) i j, ?_, ?_, ?_, ?_, ?_⟩
    · intro α
      induction α using Fin.lastCases with
      | last => simpa using hu
      | cast β => simpa using hτI β
    · intro α
      induction α using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact ⟨hj, hej⟩
      | cast β => simpa using hiI β
    · intro α
      induction α using Fin.lastCases with
      | last => simp
      | cast β => simpa using hcI β
    · intro α
      induction α using Fin.lastCases with
      | last => intro l hl hle; simp only [Fin.snoc_last] at hle; simpa using hcl2 l hl hle
      | cast β => intro l hl hle; simp only [Fin.snoc_castSucc] at hle; simpa using hfarI β l hl hle
    · intro α β hab
      induction α using Fin.lastCases with
      | last =>
        induction β using Fin.lastCases with
        | last => exact absurd rfl hab
        | cast β => simpa using (hcq _ (hmemQ β)).le
      | cast α' =>
        induction β using Fin.lastCases with
        | last => simpa [norm_sub_rev] using (hcq _ (hmemQ α')).le
        | cast β' => simpa using hsepI α' β' (fun h => hab (by rw [h]))
  have hle := hleM (M + 1) hnew
  omega

end ChaosF.Proofs
