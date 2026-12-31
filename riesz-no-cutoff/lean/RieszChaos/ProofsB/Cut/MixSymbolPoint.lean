module

public import RieszChaos.ProofsB.Cut.MixSymbolShell
public import RieszChaos.ProofsB.Cut.MixJetPointShell

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Jets of a sum, with the bounds `A * L^k` and `B * L^k`. -/
theorem cut_mix_jets_add {f g : E → ℝ} {q : E} {A B L : ℝ} (hf : ContDiff ℝ 3 f)
    (hg : ContDiff ℝ 3 g) (hA : ∀ k ≤ 3, ‖iteratedFDeriv ℝ k f q‖ ≤ A * L ^ k)
    (hB : ∀ k ≤ 3, ‖iteratedFDeriv ℝ k g q‖ ≤ B * L ^ k) :
    ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (fun y => f y + g y) q‖ ≤ (A + B) * L ^ k := by
  intro k hk
  rw [fun_iteratedFDeriv_add_apply (hf.of_le (by exact_mod_cast hk)).contDiffAt
    (hg.of_le (by exact_mod_cast hk)).contDiffAt]
  exact (norm_add_le _ _).trans ((add_le_add (hA k hk) (hB k hk)).trans_eq (by ring))

/-- Jets of a difference, with the bounds `A * L^k` and `B * L^k`. -/
theorem cut_mix_jets_sub {f g : E → ℝ} {q : E} {A B L : ℝ} (hf : ContDiff ℝ 3 f)
    (hg : ContDiff ℝ 3 g) (hA : ∀ k ≤ 3, ‖iteratedFDeriv ℝ k f q‖ ≤ A * L ^ k)
    (hB : ∀ k ≤ 3, ‖iteratedFDeriv ℝ k g q‖ ≤ B * L ^ k) :
    ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (fun y => f y - g y) q‖ ≤ (A + B) * L ^ k := by
  intro k hk
  rw [fun_iteratedFDeriv_sub_apply (hf.of_le (by exact_mod_cast hk)).contDiffAt
    (hg.of_le (by exact_mod_cast hk)).contDiffAt]
  exact (norm_sub_le _ _).trans ((add_le_add (hA k hk) (hB k hk)).trans_eq (by ring))

/-- A constant function has no derivative of positive order, and its value is bounded by `B`. -/
theorem cut_mix_const_jets (c : ℝ) (q : E) {B L : ℝ} (hB : ‖c‖ ≤ B) (hL : 1 ≤ L) :
    ∀ k : ℕ, ‖iteratedFDeriv ℝ k (fun _ : E => c) q‖ ≤ B * L ^ k := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hB
  · have h0 := mul_nonneg ((norm_nonneg c).trans hB) (pow_nonneg (zero_le_one.trans hL) k)
    simpa [iteratedFDeriv_const_of_ne hk.ne'] using h0

/-- Composition of a position map with a real-valued function, with the jet scale `(r+u)/r`. -/
theorem cut_mix_real_comp_jets {p : E → Pos} {g : Pos → ℝ}
    (hp : ContDiff ℝ 3 p) (hg : ContDiff ℝ 3 g) (q : E)
    {C B r u : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hu : 0 ≤ u)
    (hpB : ∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j p q‖ ≤ C * u)
    (hgB : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j g (p q)‖ ≤ B * r ^ (-(j : ℝ))) :
    ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (g ∘ p) q‖ ≤
      6 * (max 1 C) ^ 3 * B * ((r + u) / r) ^ k := by
  let L := (r + u) / r
  have hL : 1 ≤ L := (le_div_iff₀ hr).2 (by linarith)
  have hp' (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ 3) :
      ‖iteratedFDeriv ℝ j p q‖ ≤ C * r * L ^ j := by
    refine (hpB j hj hjn).trans ?_
    calc
      C * u ≤ C * (r + u) := by gcongr; linarith
      _ = C * r * L := by dsimp [L]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa using pow_le_pow_right₀ hL hj) (mul_nonneg hC hr.le)
  have h6 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  simpa only [h6, L] using
    mthree_norm_comp_jets hp hg q hr (zero_le_one.trans hL) hp' hgB

/-- Pointwise jets of the kernel of a mixture trial with a general symbol, along two phase
maps: the linearised part, the field term and the constant. -/
theorem cut_mix_q_point_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {η : ℝ}
    (hs : cut_mix_symbol_jets D η) {C : ℝ} (hC : 0 ≤ C) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ N ≥ 2, ∀ t ∈ profileTimeInterval D.T, ∀ r u : ℝ, 0 < r → 0 ≤ u →
      ∀ (a b : E → Phase) (q : E), ContDiff ℝ 3 a → ContDiff ℝ 3 b →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j a q‖ ≤ C) →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j b q‖ ≤ C) →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun y => (a y).1) q‖ ≤ C * u) →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun y => (b y).1) q‖ ≤ C * u) →
      ContDiff ℝ 3 (fun y => cut_mix_q D r N t (a y) (b y)) ∧
      ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (fun y => cut_mix_q D r N t (a y) (b y)) q‖ ≤
        J * (N:ℝ)^η * ((r + u) / r) ^ k *
          (r ^ (-D.α) * (if ‖(a q).1 - (b q).1‖ ≤ 2 * r then 1 else 0) + r ^ (3 - D.α)) := by
  obtain ⟨Cf, hCf, hf⟩ := cut_mix_shell_field_jets D hm
  obtain ⟨Dl, hDl, hl⟩ := cut_mix_linearised_shell_jets (E := E) (α := D.α) (χ := D.χ)
    D.hχ hC hCf
  obtain ⟨Cg, hCg, hg⟩ := cut_mix_G_jets D hm hs
  obtain ⟨Cc, hCc, hc⟩ := cut_mix_c_bound D hm hs
  have hs' := hs
  unfold cut_mix_symbol_jets at hs'
  obtain ⟨S, hS, hsym⟩ := hs'
  have hM : 0 ≤ 6 * (max 1 C) ^ 3 := by positivity
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  refine ⟨2 * Dl * S + 2 * (6 * (max 1 C) ^ 3) * Cg + 2 * Cc,
    add_nonneg (add_nonneg (mul_nonneg (mul_nonneg h2 hDl) hS)
      (mul_nonneg (mul_nonneg h2 hM) hCg)) (mul_nonneg h2 hCc), ?_⟩
  intro N hN t ht r u hr hu a b q ha hb haJ hbJ hxa hxb
  have hN1 : 1 ≤ N := by omega
  have hNη : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg (Nat.cast_nonneg N) η
  have hψ : ContDiff ℝ 3 (D.a N t) ∧ ∀ m ≤ 3, ∀ z, ‖iteratedFDeriv ℝ m (D.a N t) z‖ ≤
      S * (N : ℝ) ^ η := hsym N hN t ht
  have hf' : ∀ r' : ℝ, 0 < r' → ContDiff ℝ 4 (shellRieszField D.α D.χ r' (D.F N) t) ∧
      ∀ m : ℕ, m ≤ 3 → ∀ x : Pos,
        ‖iteratedFDeriv ℝ m (shellRieszField D.α D.χ r' (D.F N) t) x‖ ≤
          Cf * r' ^ (3 - D.α - (m : ℝ)) := by
    intro r' hr'
    exact hf N hN1 r' hr' t ht
  obtain ⟨hc1, hj1⟩ := hl (D.a N t) (D.F N) t (S * (N : ℝ) ^ η) (mul_nonneg hS hNη) hψ hf' r u
    hr hu a b q ha hb haJ hxa hxb
  obtain ⟨hc2, hj2⟩ := hl (D.a N t) (D.F N) t (S * (N : ℝ) ^ η) (mul_nonneg hS hNη) hψ hf' r u
    hr hu b a q hb ha hbJ hxb hxa
  rw [norm_sub_rev (b q).1 (a q).1] at hj2
  have hL : 1 ≤ (r + u) / r := (le_div_iff₀ hr).2 (by linarith)
  have hgc : ContDiff ℝ 3 (cut_mix_G D r N t) := (hg N hN r hr t ht).1.of_le (by norm_num)
  have hG' : ∀ j ≤ 3, ∀ x : Pos, ‖iteratedFDeriv ℝ j (cut_mix_G D r N t) x‖ ≤
      (Cg * (N : ℝ) ^ η * r ^ (3 - D.α)) * r ^ (-(j : ℝ)) := by
    intro j hj x
    have h := (hg N hN r hr t ht).2 j hj x
    rw [sub_eq_add_neg (3 - D.α), Real.rpow_add hr] at h
    exact h.trans_eq (by ring)
  have hpa : ContDiff ℝ 3 (fun y => (a y).1) := contDiff_fst.comp ha
  have hpb : ContDiff ℝ 3 (fun y => (b y).1) := contDiff_fst.comp hb
  have hGa := cut_mix_real_comp_jets hpa hgc q hC hr hu hxa (fun j hj => hG' j hj (a q).1)
  have hGb := cut_mix_real_comp_jets hpb hgc q hC hr hu hxb (fun j hj => hG' j hj (b q).1)
  have hcn : ‖2 * cut_mix_c D r N t‖ ≤ 2 * (Cc * (N : ℝ) ^ η * r ^ (3 - D.α)) := by
    rw [Real.norm_eq_abs, abs_mul, abs_two]
    linarith [hc N hN r hr t ht]
  have hK := cut_mix_const_jets (E := E) (2 * cut_mix_c D r N t) q hcn hL
  obtain ⟨X, hXd⟩ : ∃ X : ℝ, X = r ^ (-D.α) * (if ‖(a q).1 - (b q).1‖ ≤ 2 * r then 1 else 0) :=
    ⟨_, rfl⟩
  obtain ⟨V, hVd⟩ : ∃ V : ℝ, V = r ^ (3 - D.α) := ⟨_, rfl⟩
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (r + u) / r := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hXd]; exact mul_nonneg (Real.rpow_nonneg hr.le _) (by split_ifs <;> norm_num)
  have hV0 : 0 ≤ V := by rw [hVd]; exact Real.rpow_nonneg hr.le _
  have hL0 : 1 ≤ L := by rw [hLd]; exact hL
  rw [← hXd, ← hVd] at hj1 hj2
  rw [← hLd] at hj1 hj2
  rw [← hVd] at hGa hGb hK
  rw [← hLd] at hGa hGb hK
  have hPa : ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (fun y => cut_mix_lin D r N t (a y) (b y)) q‖ ≤
      (Dl * (S * (N : ℝ) ^ η) * (X + V)) * L ^ k :=
    fun k hk => (hj1 k hk).trans_eq (by ring)
  have hPb : ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (fun y => cut_mix_lin D r N t (b y) (a y)) q‖ ≤
      (Dl * (S * (N : ℝ) ^ η) * (X + V)) * L ^ k :=
    fun k hk => (hj2 k hk).trans_eq (by ring)
  have hGa' : ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (fun y => cut_mix_G D r N t (a y).1) q‖ ≤
      6 * (max 1 C) ^ 3 * (Cg * (N : ℝ) ^ η * V) * L ^ k :=
    fun k hk => (hGa k hk).trans_eq (by ring)
  have hGb' : ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (fun y => cut_mix_G D r N t (b y).1) q‖ ≤
      6 * (max 1 C) ^ 3 * (Cg * (N : ℝ) ^ η * V) * L ^ k :=
    fun k hk => (hGb k hk).trans_eq (by ring)
  have hsP := cut_mix_jets_add (f := fun y => cut_mix_lin D r N t (a y) (b y))
    (g := fun y => cut_mix_lin D r N t (b y) (a y)) hc1 hc2 hPa hPb
  have hsG := cut_mix_jets_add (f := fun y => cut_mix_G D r N t (a y).1)
    (g := fun y => cut_mix_G D r N t (b y).1) (hgc.comp hpa) (hgc.comp hpb) hGa' hGb'
  have hsub := cut_mix_jets_sub (f := fun y => cut_mix_lin D r N t (a y) (b y) +
      cut_mix_lin D r N t (b y) (a y)) (g := fun y => cut_mix_G D r N t (a y).1 +
      cut_mix_G D r N t (b y).1) (hc1.add hc2) ((hgc.comp hpa).add (hgc.comp hpb)) hsP hsG
  have hsum := cut_mix_jets_add (f := fun y => cut_mix_lin D r N t (a y) (b y) +
      cut_mix_lin D r N t (b y) (a y) - (cut_mix_G D r N t (a y).1 + cut_mix_G D r N t (b y).1))
    (g := fun _ : E => 2 * cut_mix_c D r N t) ((hc1.add hc2).sub ((hgc.comp hpa).add
      (hgc.comp hpb))) contDiff_const hsub (fun k _ => hK k)
  refine ⟨((hc1.add hc2).sub ((hgc.comp hpa).add (hgc.comp hpb))).add contDiff_const, ?_⟩
  intro k hk
  rw [← hXd, ← hVd, ← hLd]
  refine (hsum k hk).trans ?_
  have hM' : 0 ≤ 6 * (max 1 C) ^ 3 := hM
  have hLk : 0 ≤ L ^ k := pow_nonneg (zero_le_one.trans hL0) k
  have hd : (2 * Dl * S + 2 * (6 * (max 1 C) ^ 3) * Cg + 2 * Cc) * (N : ℝ) ^ η * L ^ k * (X + V)
      - ((Dl * (S * (N : ℝ) ^ η) * (X + V) + Dl * (S * (N : ℝ) ^ η) * (X + V)) +
        (6 * (max 1 C) ^ 3 * (Cg * (N : ℝ) ^ η * V) + 6 * (max 1 C) ^ 3 * (Cg * (N : ℝ) ^ η * V))
        + 2 * (Cc * (N : ℝ) ^ η * V)) * L ^ k
      = (2 * (6 * (max 1 C) ^ 3) * Cg + 2 * Cc) * ((N : ℝ) ^ η * L ^ k * X) := by ring
  have hpos : 0 ≤ (2 * (6 * (max 1 C) ^ 3) * Cg + 2 * Cc) * ((N : ℝ) ^ η * L ^ k * X) :=
    mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg h2 hM') hCg) (mul_nonneg h2 hCc))
      (mul_nonneg (mul_nonneg hNη hLk) hX0)
  linarith

end RieszChaos.ProofsB
