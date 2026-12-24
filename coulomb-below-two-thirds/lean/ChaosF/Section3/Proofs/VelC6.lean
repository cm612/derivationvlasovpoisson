module

public import ChaosF.Section3.Proofs.VelC5
public import ChaosF.Section3.Proofs.MkDataB

/-! # Part F, Section 3: velocity centres, the maximal family (FILE VelC6, prefix `vc6_`)

`velocity_centres_of`: the centres `Q` are the velocities of a family of maximal size. By `vlc_claim` every family
has at most `N^(-c₂) k` elements; a family which misses a point (its velocity is far from all the centres and from all
the launch velocities) can be extended by one element, which contradicts maximality. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

/-- A family of velocity centres of the prefix `(n, t)` with radius `R`: the hypotheses of `vlc_claim`. -/
def vc6Fam {N : ℕ} (D : Block N) (H : Entries N) (n : ℕ) (t R : ℝ) (n' : ℕ) (c : Fin n' → Phase)
    (τ : Fin n' → ℝ) (i : Fin n' → Fin N) : Prop :=
  (∀ α, τ α ∈ Icc 0 t) ∧ (∀ α, i α ∈ H.before D n ∧ H.entry D (i α) ≤ τ α) ∧
  (∀ α, (c α).2 = (D.γ (τ α) (i α)).2) ∧
  (∀ α, ∀ l ∈ H.before D n, H.entry D l ≤ τ α → 100 * R < ‖(c α).2 - (D.γ 0 l).2‖) ∧
  (∀ α β, α ≠ β → 100 * R ≤ ‖(c α).2 - (c β).2‖)

/-- There is a family of velocity centres of size `n'`. -/
def vc6Sizes {N : ℕ} (D : Block N) (H : Entries N) (n : ℕ) (t R : ℝ) (n' : ℕ) : Prop :=
  ∃ (c : Fin n' → Phase) (τ : Fin n' → ℝ) (i : Fin n' → Fin N), vc6Fam D H n t R n' c τ i

/-- A sub-family (the first `n₁` indices of a family of size `n₂`). -/
lemma vc6_restrict {N : ℕ} {D : Block N} {H : Entries N} {n : ℕ} {t R : ℝ} {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    {c : Fin n₂ → Phase} {τ : Fin n₂ → ℝ} {i : Fin n₂ → Fin N} (hf : vc6Fam D H n t R n₂ c τ i) :
    vc6Fam D H n t R n₁ (fun α => c (Fin.castLE h α)) (fun α => τ (Fin.castLE h α))
      (fun α => i (Fin.castLE h α)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  refine ⟨fun α => h1 _, fun α => h2 _, fun α => h3 _, fun α => h4 _, fun α β hab => h5 _ _ ?_⟩
  intro heq
  apply hab
  apply Fin.ext
  have := congrArg Fin.val heq
  simpa [Fin.castLE] using this

/-- **The velocity centres** (`velocity_centres` of `Mixed.lean`, with the bump estimate as hypothesis `hB`). -/
theorem velocity_centres_of (hB : vlc_BumpsStmt) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ)
    (K CR c₁ : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) (hc₁ : 0 < c₁) :
    ∃ c : ℝ, 0 < c ∧ ∃ m N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ →
      D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t → ∀ R : ℝ, (N : ℝ) ^ c₁ * sc eW N ≤ R →
        R ≤ (N : ℝ) ^ (-c₁) →
        ∃ Q : Finset Pos, (Q.card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧ (∀ q ∈ Q, ‖q‖ ≤ (N : ℝ) ^ m) ∧
          ∀ u ∈ Icc 0 t, ∀ i ∈ H.before D n, H.entry D i ≤ u →
            (∃ q ∈ Q, ‖(D.γ u i).2 - q‖ ≤ 100 * R) ∨
              ∃ l ∈ H.before D n, H.entry D l ≤ u ∧ ‖(D.γ u i).2 - (D.γ 0 l).2‖ ≤ 100 * R := by
  obtain ⟨c₂, hc₂, Nc, hcl⟩ := vlc_claim hB ζ hζ T pad Cf cf m₀ m₁ K CR c₁ hK hCR hc₁
  obtain ⟨N₃, hN₃⟩ := vc5_eventually c₂ hc₂ 3
  obtain ⟨N₇, hNum⟩ := mk_numeric CR hCR
  refine ⟨c₂, hc₂, 3, max (max Nc N₃) (N₇ + 3), ?_⟩
  intro f N hN hN2 D hζD hR' H hH n t hP R hR1 hR2
  have hNc : Nc ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN3' : N₃ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN7 : N₇ ≤ N := by have := le_trans (le_max_right _ _) hN; omega
  have hN3 : 3 ≤ N := by have := le_trans (le_max_right _ _) hN; omega
  have hNx : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by linarith
  have hN3R : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hcl' := hcl f N hNc hN2 D hζD hR' H hH n t hP R hR1 hR2
  have hPhys := hR'.physical
  obtain ⟨hcur, -, -⟩ := hP
  have ht0 : 0 ≤ t := hcur.2.1
  have htf : t ≤ D.tf := hcur.2.2.1
  obtain ⟨hβ1, hβ2⟩ := hPhys.beta
  obtain ⟨-, -, -, hN4, hN5, -⟩ := hNum N hN7 hN3 D.β hβ1 hβ2
  have ht1 : t ≤ 1 := (htf.trans hPhys.range.2).trans hN5
  have hM : 8 / D.ε ^ 2 * t ≤ (N : ℝ) ^ 2 := by
    have h1 : 8 / D.ε ^ 2 * t ≤ 8 / D.ε ^ 2 * (2 * sc eH N) :=
      mul_le_mul_of_nonneg_left (htf.trans hPhys.range.2) (by positivity)
    exact h1.trans hN4
  have hbox_all := mk_box D hPhys hN2 hN3R hR'.box ht0 htf ht1 hM
  have hk1 : (1 : ℝ) ≤ D.k := by
    refine le_trans ?_ hR'.k_low
    unfold likelihoodScale
    exact Real.one_le_rpow hNx (by unfold eta; norm_num)
  have hk0 : 0 ≤ D.k := by linarith
  have hx : (N : ℝ) ^ (-c₂) * (N : ℝ) ^ c₂ = 1 := by
    rw [← Real.rpow_add hNpos]; simp
  -- every family has at most `N^(-c₂) k` elements
  have hF1 : ∀ n' (c : Fin n' → Phase) (τ : Fin n' → ℝ) (i : Fin n' → Fin N),
      vc6Fam D H n t R n' c τ i → (n' : ℝ) ≤ (N : ℝ) ^ (-c₂) * D.k := by
    intro n' c τ i hf
    by_cases hk : (n' : ℝ) ≤ D.k
    · exact hcl' n' c τ i hk hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
    · exfalso
      have hn1le : ((⌊D.k⌋₊ : ℕ) : ℝ) ≤ D.k := Nat.floor_le hk0
      have hlt : ⌊D.k⌋₊ < n' := by
        have : ((⌊D.k⌋₊ : ℕ) : ℝ) < n' := lt_of_le_of_lt hn1le (not_le.1 hk)
        exact_mod_cast this
      have hr := vc6_restrict hlt.le hf
      have hr' := hcl' ⌊D.k⌋₊ _ _ _ (hn1le) hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2
      have h1 : 1 ≤ ⌊D.k⌋₊ := Nat.le_floor (by exact_mod_cast hk1)
      have h1' : (1 : ℝ) ≤ ((⌊D.k⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
      have hkl := Nat.lt_floor_add_one D.k
      have hx0 : 0 ≤ (N : ℝ) ^ (-c₂) := Real.rpow_nonneg hNpos.le _
      have hy3 : 3 ≤ (N : ℝ) ^ c₂ := hN₃ N hN3'
      have hx3 : 3 * (N : ℝ) ^ (-c₂) ≤ 1 := by nlinarith
      nlinarith
  -- the sizes of families form a bounded nonempty set of naturals
  have hbdd : ∀ n', vc6Sizes D H n t R n' → n' ≤ ⌊D.k⌋₊ := by
    rintro n' ⟨c, τ, i, hf⟩
    apply Nat.le_floor
    have h1 := hF1 n' c τ i hf
    have hx0 : 0 ≤ (N : ℝ) ^ (-c₂) := Real.rpow_nonneg hNpos.le _
    have hx1 : (N : ℝ) ^ (-c₂) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNx (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hx1 hk0]
  have hBdd : BddAbove {n' : ℕ | vc6Sizes D H n t R n'} := ⟨⌊D.k⌋₊, fun n' hn' => hbdd n' hn'⟩
  have hne : {n' : ℕ | vc6Sizes D H n t R n'}.Nonempty := by
    refine ⟨0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, ?_⟩
    exact ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = sSup {n' : ℕ | vc6Sizes D H n t R n'} := ⟨_, rfl⟩
  have hMmem : vc6Sizes D H n t R M := by rw [hMdef]; exact Nat.sSup_mem hne hBdd
  have hleM : ∀ n', vc6Sizes D H n t R n' → n' ≤ M := fun n' hn' => by
    rw [hMdef]; exact le_csSup hBdd hn'
  obtain ⟨c, τ, i, hfam⟩ := hMmem
  obtain ⟨hτI, hiI, hcI, hfarI, hsepI⟩ := hfam
  have hMk := hF1 M c τ i ⟨hτI, hiI, hcI, hfarI, hsepI⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset Pos, Q = Finset.univ.image (fun α : Fin M => (c α).2) := ⟨_, rfl⟩
  have hQcard : (Q.card : ℝ) ≤ (N : ℝ) ^ (-c₂) * D.k := by
    have h1 : Q.card ≤ M := by
      rw [hQ]
      calc (Finset.univ.image (fun α : Fin M => (c α).2)).card ≤ (Finset.univ : Finset (Fin M)).card :=
            Finset.card_image_le
        _ = M := by simp
    exact le_trans (by exact_mod_cast h1) hMk
  have hQnorm : ∀ q ∈ Q, ‖q‖ ≤ (N : ℝ) ^ 3 := by
    intro q hq
    rw [hQ, Finset.mem_image] at hq
    obtain ⟨α, -, rfl⟩ := hq
    rw [hcI α]
    exact (norm_snd_le _).trans (hbox_all _ _ (hτI α))
  have hmemQ : ∀ α : Fin M, (c α).2 ∈ Q := fun α => by
    rw [hQ]; exact Finset.mem_image.2 ⟨α, Finset.mem_univ _, rfl⟩
  refine ⟨Q, hQcard, hQnorm, ?_⟩
  intro u hu j hj hej
  by_contra hcon
  push_neg at hcon
  obtain ⟨hcq, hcl2⟩ := hcon
  have hnew : vc6Sizes D H n t R (M + 1) := by
    refine ⟨Fin.snoc (α := fun _ => Phase) c ((0 : Pos), (D.γ u j).2),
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
