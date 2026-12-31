module

public import RieszChaos.ProofsB.M3.PointBilinear
public import RieszChaos.ProofsB.M3.PointCompose
public import RieszChaos.ProofsB.Cut.MarkAddPrimitive

@[expose] public section

namespace RieszChaos.ProofsB

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The pointwise support and derivative estimate before symmetrisation. -/
theorem cut_sym_linearised_point_jets {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {C F : ℝ} (hC : 0 ≤ C) (hF : 0 ≤ F) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : ℝ → Phase → ℝ) (A : ℝ→Phase→Pos) (t S : ℝ), 0 ≤ S →
      (ContDiff ℝ 3 (A t) ∧
        ∀ m ≤ 3, ∀ z, ‖iteratedFDeriv ℝ m (A t) z‖ ≤ S) →
      (∀ r : ℝ, 0 < r → ContDiff ℝ 4 (shellRieszField α χ r f t) ∧
        ∀ m ≤ 3, ∀ x, ‖iteratedFDeriv ℝ m (shellRieszField α χ r f t) x‖ ≤
          F*r^(3-α-(m:ℝ))) →
      ∀ r u : ℝ, 0 < r → 0 ≤ u →
      ∀ (a b : E → Phase) (q : E), ContDiff ℝ 3 a → ContDiff ℝ 3 b →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j a q‖ ≤ C) →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun y => (a y).1) q‖ ≤ C * u) →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun y => (b y).1) q‖ ≤ C * u) →
      ContDiff ℝ 3 (fun y => ⟪A t (a y),shellRieszKernel α χ r ((a y).1-(b y).1)-shellRieszField α χ r f t (a y).1⟫_ℝ) ∧
      ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (fun y => ⟪A t (a y),shellRieszKernel α χ r ((a y).1-(b y).1)-shellRieszField α χ r f t (a y).1⟫_ℝ) q‖ ≤
        D * S * ((r + u) / r) ^ k *
          (r ^ (-α) * (if ‖(a q).1 - (b q).1‖ ≤ 2 * r then 1 else 0) + r ^ (3 - α)) := by
  obtain ⟨K, hK, hk⟩ := mthree_kernel_jet_bounds (α := α) hχ 3
  let A := 6 * (max 1 C) ^ 3
  let M := 6 * (max 1 (2 * C)) ^ 3
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨8 * A * M * max K F, by positivity, ?_⟩
  intro f A' t S hS hs he r u hr hu a b q ha hb haJ hxaJ hxbJ
  let X : E → Pos := fun y => (a y).1
  let Y : E → Pos := fun y => (b y).1
  let Z : E → Pos := fun y => X y - Y y
  let L := (r + u) / r
  let I : ℝ := if ‖Z q‖ ≤ 2 * r then 1 else 0
  let U := r ^ (-α) * I
  let V := r ^ (3 - α)
  have hI : 0 ≤ I := by dsimp [I]; split <;> norm_num
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hL : 1 ≤ L := (le_div_iff₀ hr).2 (by linarith)
  have hX : ContDiff ℝ 3 X := contDiff_fst.comp ha
  have hY : ContDiff ℝ 3 Y := contDiff_fst.comp hb
  have hZ : ContDiff ℝ 3 Z := hX.sub hY
  have hXJ (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 3) :
      ‖iteratedFDeriv ℝ j X q‖ ≤ (2 * C) * u :=
    (hxaJ j hj hj').trans (by nlinarith)
  have hZJ (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 3) :
      ‖iteratedFDeriv ℝ j Z q‖ ≤ (2 * C) * u := by
    unfold Z
    rw [fun_iteratedFDeriv_sub_apply (hX.of_le (by exact_mod_cast hj')).contDiffAt
      (hY.of_le (by exact_mod_cast hj')).contDiffAt]
    exact (norm_sub_le _ _).trans (by
      have hx := hxaJ j hj hj'
      have hy := hxbJ j hj hj'
      change ‖iteratedFDeriv ℝ j X q‖ ≤ C * u at hx
      change ‖iteratedFDeriv ℝ j Y q‖ ≤ C * u at hy
      linarith)
  let s := A' t ∘ a
  let d := shellRieszKernel α χ r ∘ Z
  let e := shellRieszField α χ r f t ∘ X
  have hsc : ContDiff ℝ 3 (A' t) := hs.1
  have hdc : ContDiff ℝ 3 (shellRieszKernel α χ r) :=
    (mthree_kernel_smooth hχ hr).of_le (by simp)
  have hec : ContDiff ℝ 3 (shellRieszField α χ r f t) := (he r hr).1.of_le (by decide)
  have hsJ : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j s q‖ ≤ A*S :=
    mthree_uniform_comp_jets ha hsc q haJ (fun j hj => hs.2 j hj (a q))
  have hdJ : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j d q‖ ≤ M * (K * U) * L ^ j := by
    apply mthree_pos_comp_jets hZ hdc q (by positivity) hr hu hZJ
    intro j hj
    have h := hk r hr j hj (Z q)
    change ‖iteratedFDeriv ℝ j _ (Z q)‖ ≤ (K * U) * r ^ (-(j : ℝ))
    rw [sub_eq_add_neg, Real.rpow_add hr] at h
    exact h.trans_eq (by change K * (r ^ (-α) * r ^ (-(j : ℝ))) * I = _; unfold U; ring)
  have heJ : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j e q‖ ≤ M * (F * V) * L ^ j := by
    apply mthree_pos_comp_jets hX hec q (by positivity) hr hu hXJ
    intro j hj
    have h := (he r hr).2 j hj (X q)
    rw [sub_eq_add_neg (3 - α), Real.rpow_add hr] at h
    exact h.trans_eq (by unfold V; ring)
  have hde : ContDiff ℝ 3 (fun y => d y - e y) := (hdc.comp hZ).sub (hec.comp hX)
  have hdeJ (j : ℕ) (hj : j ≤ 3) :
      ‖iteratedFDeriv ℝ j (fun y => d y - e y) q‖ ≤ (M * max K F * (U + V)) * L ^ j := by
    rw [fun_iteratedFDeriv_sub_apply ((hdc.comp hZ).of_le (by exact_mod_cast hj)).contDiffAt
      ((hec.comp hX).of_le (by exact_mod_cast hj)).contDiffAt]
    refine (norm_sub_le _ _).trans (add_le_add (hdJ j hj) (heJ j hj) |>.trans ?_)
    have hL0 := zero_le_one.trans hL
    calc
      _ ≤ M * (max K F * U) * L ^ j + M * (max K F * V) * L ^ j := by gcongr <;> simp
      _ = _ := by ring
  change ContDiff ℝ 3 (fun y => ⟪s y, d y - e y⟫_ℝ) ∧ _
  refine ⟨(hsc.comp ha).inner ℝ hde, fun k hk' => ?_⟩
  change ‖iteratedFDeriv ℝ k (fun y => ⟪s y, d y - e y⟫_ℝ) q‖ ≤
    (8 * A * M * max K F) * S * L ^ k * (U + V)
  refine (mthree_inner_jets (hsc.comp ha) hde q (mul_nonneg hA hS) hL hsJ hdeJ k hk').trans ?_
  rw [show (8 * A * M * max K F) * S * L ^ k * (U + V) =
    8 * (A*S) * (M * max K F * (U + V)) * L ^ k by ring]
  gcongr
  exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk').trans_eq (by norm_num)

/-- Pointwise jets of the symmetrised shell kernel along two phase maps.
The position jets of both maps carry the short-time factor `u`. -/
theorem cut_sym_field_sub_point_jets {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {C F : ℝ} (hC : 0 ≤ C) (hF : 0 ≤ F) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : ℝ → Phase → ℝ) (A : ℝ→Phase→Pos) (t S : ℝ), 0 ≤ S →
      (ContDiff ℝ 3 (A t) ∧
        ∀ m ≤ 3, ∀ z, ‖iteratedFDeriv ℝ m (A t) z‖ ≤ S) →
      (∀ r : ℝ, 0 < r → ContDiff ℝ 4 (shellRieszField α χ r f t) ∧
        ∀ m ≤ 3, ∀ x, ‖iteratedFDeriv ℝ m (shellRieszField α χ r f t) x‖ ≤
          F*r^(3-α-(m:ℝ))) →
      (∀ r : ℝ, 0 < r → ∀ x : Pos,
        (∫ v : Phase,shellRieszKernel α χ r (x-position v) ∂vlasovMeasure f t)=shellRieszField α χ r f t x) →
      ∀ r u : ℝ, 0 < r → 0 ≤ u →
      ∀ (a b : E → Phase) (q : E), ContDiff ℝ 3 a → ContDiff ℝ 3 b →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j a q‖ ≤ C) →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j b q‖ ≤ C) →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun y => (a y).1) q‖ ≤ C * u) →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun y => (b y).1) q‖ ≤ C * u) →
      ContDiff ℝ 3 (fun y => cut_mark_shell_field α χ r f A t (a y) (b y)) ∧
      ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (fun y => cut_mark_shell_field α χ r f A t (a y) (b y)) q‖ ≤
        D * S * ((r + u) / r) ^ k *
          (r ^ (-α) * (if ‖(a q).1 - (b q).1‖ ≤ 2 * r then 1 else 0) + r ^ (3 - α)) := by
  obtain ⟨D, hD, h⟩ := cut_sym_linearised_point_jets (E := E) (α := α) hχ hC hF
  refine ⟨2 * D, by positivity, ?_⟩
  intro f A t S hS hs he hf r u hr hu a b q ha hb haJ hbJ hxa hxb
  obtain ⟨hab, habJ⟩ := h f A t S hS hs he r u hr hu a b q ha hb haJ hxa hxb
  obtain ⟨hba, hbaJ⟩ := h f A t S hS hs he r u hr hu b a q hb ha hbJ hxb hxa
  let p := fun y => ⟪A t (a y),shellRieszKernel α χ r ((a y).1-(b y).1)-shellRieszField α χ r f t (a y).1⟫_ℝ
  let p' := fun y => ⟪A t (b y),shellRieszKernel α χ r ((b y).1-(a y).1)-shellRieszField α χ r f t (b y).1⟫_ℝ
  have hshell : (fun y=>cut_mark_shell_field α χ r f A t (a y) (b y)) = fun y=>p y+p' y := by
    funext y
    unfold cut_mark_shell_field mthree_raw_symbol_shell p p' position
    dsimp only
    have hf' := hf r hr
    simp only [position] at hf'
    rw [hf', hf', ←neg_sub (a y).1 (b y).1,shl_shellRieszKernel_neg,
      inner_sub_left,inner_sub_right,inner_sub_right,inner_neg_right]
    ring
  rw [hshell]
  refine ⟨hab.add hba, fun k hk => ?_⟩
  change ‖iteratedFDeriv ℝ k (fun y => p y + p' y) q‖ ≤ _
  rw [fun_iteratedFDeriv_add_apply (hab.of_le (by exact_mod_cast hk)).contDiffAt
    (hba.of_le (by exact_mod_cast hk)).contDiffAt]
  have h₁ := habJ k hk
  have h₂ := hbaJ k hk
  rw [norm_sub_rev (b q).1 (a q).1] at h₂
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))


end RieszChaos.ProofsB
