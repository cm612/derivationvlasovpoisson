module

public import RepulsiveChaos.Long.End.Log
public import RepulsiveChaos.Stress.Pressure.Defs
public import RepulsiveChaos.Stress.Rest.ActionBound
public import RepulsiveChaos.Stress.Rest.Growing.Defs
public import RepulsiveChaos.Stress.Rest.Removable.Defs

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.LongEnd
open MeasureTheory Set

theorem block_scaling {W s lam : ℝ} (hW : 0 < W) (hs : 0 < s) (hlam : lam = s ^ 2 / W ^ 2) :
    W ^ 2 * Real.sqrt lam = W * s ∧ W ^ 2 * lam = s ^ 2 := by
  rw [hlam]
  constructor
  · rw [Real.sqrt_div (sq_nonneg s), Real.sqrt_sq hs.le, Real.sqrt_sq hW.le]
    field_simp
  · field_simp

theorem block_params_pos (δ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    0 < bumpW δ N ∧ 0 < scatterS δ N := by
  have hn : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold bumpW scatterS charge coreRadius
  exact ⟨Real.rpow_pos_of_pos hn _, Real.sqrt_pos.2 (div_pos (inv_pos.2 hn) (Real.rpow_pos_of_pos hn _))⟩

theorem log_add_pow_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → logScale N + (N : ℝ) ^ (δ / 4) ≤ 2 * (N : ℝ) ^ (δ / 4) := by
  obtain ⟨N₀,h⟩ := log_power_absorb 1 (δ/4) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  have := h N hN
  rw [Real.rpow_one] at this
  linarith

theorem workScale_rescaled (δ : ℝ) (N₀ : ℕ)
    (hlog : ∀ N : ℕ, N₀ ≤ N → logScale N + (N : ℝ) ^ (δ/4) ≤ 2 * (N : ℝ) ^ (δ/4))
    (p : StressParams) (hN : N₀ ≤ p.N) {W s : ℝ} (hW : 0 ≤ W) (hs : 0 ≤ s)
    (hscale₁ : W ^ 2 * Real.sqrt p.lam = W * s)
    (hscale₂ : W ^ 2 * p.lam = s ^ 2) :
    W ^ 2 * workScale p (δ/4) ≤
      2 * ((p.N : ℝ) ^ (δ/4) *
        ((p.k:ℝ)^(3/2:ℝ)*W*s+(p.k:ℝ)^2*s^2)) := by
  have h := mul_le_mul_of_nonneg_right (hlog p.N hN)
    (show 0 ≤ (p.k:ℝ)^(3/2:ℝ)*W*s+(p.k:ℝ)^2*s^2 by positivity)
  calc
    _ = (logScale p.N + (p.N:ℝ)^(δ/4)) *
        ((p.k:ℝ)^(3/2:ℝ)*(W^2*Real.sqrt p.lam)+(p.k:ℝ)^2*(W^2*p.lam)) := by unfold workScale; ring
    _ ≤ 2 * ((p.N : ℝ) ^ (δ/4) * ((p.k:ℝ)^(3/2:ℝ)*W*s+(p.k:ℝ)^2*s^2)) := by
      rw [hscale₁,hscale₂]
      simpa only [mul_assoc] using h

def GrowingWorkInput (D Delta sigma B delta' Cinput Cscore : ℝ) : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      prefixInput p a delta' Cinput → ∀ m : ℝ → Finset (Fin n), GrowingList p m →
      growingImpulse p a m ≤ C*Real.sqrt p.lam*(p.k:ℝ)^2 ∧
      ∀ g : ℝ × Phase → ℝ, StressScore p Cscore g →
        |signedGrowingWork p a m g| ≤ C*workScale p delta'

def RemovableWorkInput (D Delta sigma B delta' Cinput Cbump Cext : ℝ) : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      (p.k:ℝ) ≤ p.T → prefixInput p a delta' Cinput →
      ∀ m : ℝ → Finset (Fin n), GrowingList p m → growingExterior p a m ≤ Cext*p.k →
      ∀ b : RemovableBumps, b.Valid p Cbump →
      |signedGrowingWork p a m (removableTest p b)| ≤ C*workScale p delta'

/-- G4: arbitrary `D` and any speed `W` and force scale `s` with `λ = s²/W²`. -/
theorem block_work_of_inputs_general (D delta sigma B Cscore Cbump Cext : ℝ)
    (Ready : ∀ {n : ℕ}, (p : StressParams) → StressPaths n → Prop) (hdelta : 0 < delta)
    (hprefix :
      ∃ Cinput : ℝ, 0 < Cinput ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D delta sigma B → N₀ ≤ p.N → StressData p a →
      Ready p a → prefixInput p a (delta/4) Cinput)
    (hgrowing : ∀ Cinput, 0 < Cinput → GrowingWorkInput D delta sigma B (delta/4) Cinput Cscore)
    (hremovable : ∀ Cinput, 0 < Cinput → RemovableWorkInput D delta sigma B (delta/4) Cinput Cbump Cext) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D delta sigma B → N₀ ≤ p.N → StressData p a →
    Ready p a → ∀ W s : ℝ, 0 < W → 0 < s → p.lam = s^2/W^2 →
    ∀ m : ℝ → Finset (Fin n), GrowingList p m →
      W^2*growingImpulse p a m ≤ C*(p.k:ℝ)^2*W*s ∧
      (∀ g : ℝ × Phase → ℝ, StressScore p Cscore g →
        W^2*|signedGrowingWork p a m g| ≤
          C*(p.N:ℝ)^(delta/4)*((p.k:ℝ)^(3/2:ℝ)*W*s+(p.k:ℝ)^2*s^2)) ∧
      ((p.k:ℝ) ≤ p.T → growingExterior p a m ≤ Cext*p.k →
        ∀ b : RemovableBumps, b.Valid p Cbump →
        W^2*|signedGrowingWork p a m (removableTest p b)| ≤
          C*(p.N:ℝ)^(delta/4)*((p.k:ℝ)^(3/2:ℝ)*W*s+(p.k:ℝ)^2*s^2)) := by
  obtain ⟨Ci, hi, Ni, hI⟩ := hprefix
  obtain ⟨Cg, hg, Ng, hG⟩ := hgrowing Ci hi
  obtain ⟨Cr, hr, Nr, hR⟩ := hremovable Ci hi
  obtain ⟨Nl, hl⟩ := log_add_pow_le delta hdelta
  refine ⟨2*(Cg+Cr), by positivity, max (max Ni Ng) (max Nr Nl), ?_⟩
  intro n p a hpar hN ha hready W s hW hs hlam m hm
  have hNi : Ni ≤ p.N := by omega
  have hNg : Ng ≤ p.N := by omega
  have hNr : Nr ≤ p.N := by omega
  have hNl : Nl ≤ p.N := by omega
  have hP := hI p a hpar hNi ha hready
  have hgw := hG p a hpar hNg ha hP m hm
  obtain ⟨h₁,h₂⟩ := block_scaling hW hs hlam
  let X := (p.N:ℝ)^(delta/4)*((p.k:ℝ)^(3/2:ℝ)*W*s+(p.k:ℝ)^2*s^2)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hscale : W^2*workScale p (delta/4) ≤ 2*X := workScale_rescaled delta Nl hl p hNl hW.le hs.le h₁ h₂
  have hCg : Cg ≤ 2*(Cg+Cr) := by linarith
  have hwork (x C : ℝ) (hC0 : 0 ≤ C) (hCb : 2*C ≤ 2*(Cg+Cr))
      (hx : x ≤ C * workScale p (delta/4)) : W^2*x ≤ 2*(Cg+Cr)*X := calc
    _ ≤ W^2*(C*workScale p (delta/4)) := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
    _ = C*(W^2*workScale p (delta/4)) := by ring
    _ ≤ C*(2*X) := mul_le_mul_of_nonneg_left hscale hC0
    _ = (2*C)*X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hCb hX
  refine ⟨?_, ?_, ?_⟩
  · change W^2*growingImpulse p a m ≤ 2*(Cg+Cr)*(p.k:ℝ)^2*W*s
    calc
      _ ≤ W^2*(Cg*Real.sqrt p.lam*(p.k:ℝ)^2) :=
        mul_le_mul_of_nonneg_left hgw.1 (sq_nonneg _)
      _ = Cg*(p.k:ℝ)^2*W*s := by
        calc
          _ = Cg*(p.k:ℝ)^2*(W^2*Real.sqrt p.lam) := by ring
          _ = _ := by rw [show W^2*Real.sqrt p.lam = W*s from h₁]; ring
      _ ≤ _ := by gcongr
  · intro g hscore
    change W^2*|signedGrowingWork p a m g| ≤ _
    calc
      _ ≤ 2*(Cg+Cr)*X := hwork _ Cg hg.le (by linarith) (hgw.2 g hscore)
      _ = _ := by dsimp [X]; ring
  · intro hk he b hb
    change W^2*|signedGrowingWork p a m (removableTest p b)| ≤ _
    calc
      _ ≤ 2*(Cg+Cr)*X := hwork _ Cr hr.le (by linarith) (hR p a hpar hNr ha hk hP m hm he b hb)
      _ = _ := by dsimp [X]; ring

theorem block_work_of_inputs (delta sigma B Cscore Cbump Cext : ℝ)
    (Ready : ∀ {n : ℕ}, (p : StressParams) → StressPaths n → Prop) (hdelta : 0 < delta)
    (hprefix :
      ∃ Cinput : ℝ, 0 < Cinput ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p 5 delta sigma B → N₀ ≤ p.N → StressData p a →
      Ready p a → prefixInput p a (delta/4) Cinput)
    (hgrowing : ∀ Cinput, 0 < Cinput → GrowingWorkInput 5 delta sigma B (delta/4) Cinput Cscore)
    (hremovable : ∀ Cinput, 0 < Cinput → RemovableWorkInput 5 delta sigma B (delta/4) Cinput Cbump Cext) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p 5 delta sigma B → N₀ ≤ p.N → StressData p a →
    p.lam=localLambda delta p.N → Ready p a →
    ∀ m : ℝ → Finset (Fin n), GrowingList p m →
      let W := bumpW delta p.N
      let s := scatterS delta p.N
      W^2*growingImpulse p a m ≤ C*(p.k:ℝ)^2*W*s ∧
      (∀ g : ℝ × Phase → ℝ, StressScore p Cscore g →
        W^2*|signedGrowingWork p a m g| ≤
          C*(p.N:ℝ)^(delta/4)*((p.k:ℝ)^(3/2:ℝ)*W*s+(p.k:ℝ)^2*s^2)) ∧
      ((p.k:ℝ) ≤ p.T → growingExterior p a m ≤ Cext*p.k →
        ∀ b : RemovableBumps, b.Valid p Cbump →
        W^2*|signedGrowingWork p a m (removableTest p b)| ≤
          C*(p.N:ℝ)^(delta/4)*((p.k:ℝ)^(3/2:ℝ)*W*s+(p.k:ℝ)^2*s^2)) := by
  obtain ⟨C, hC, N₀, h⟩ := block_work_of_inputs_general 5 delta sigma B Cscore Cbump Cext
    (@Ready) hdelta hprefix hgrowing hremovable
  refine ⟨C, hC, N₀, fun {n} p a hpar hN ha hlam hready m hm => ?_⟩
  have h1 : 1 ≤ p.N := by have := ha.valid.1; omega
  obtain ⟨hW, hs⟩ := block_params_pos delta p.N h1
  exact h p a hpar hN ha hready _ _ hW hs hlam m hm

end RepulsiveChaos.LongEnd
