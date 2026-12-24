module

public import VPFPChaos.Endgame.Note
public import VPFPChaos.Endgame.IidBound
public import VPFPChaos.Endgame.Block
public import VPFPChaos.Endgame.SolutionData
import VPFPChaos.Stops.Total
import VPFPChaos.Stops.ExitV
import VPFPChaos.Stops.ExitQ
import VPFPChaos.Stops.ExitM
import VPFPChaos.Stops.FirstFinal

/-! The improved path-law estimate, from the existence of a good stop. -/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Hierarchy VPFPChaos.Stops VPFPChaos.Girsanov
open scoped NNReal ENNReal

variable {I : Interaction} {α Mα Λ Cρ Cℓ : ℝ} {T : ℝ≥0} {c : StopConsts}

private theorem path_numerics {fr r Cl Cb C1 P Em tvA tvB tv : ℝ}
    (hf : 0 ≤ fr) (hr : 0 ≤ r) (hl : 0 ≤ Cl) (hb : 0 ≤ Cb) (h1 : 0 ≤ C1)
    (hP : P ≤ C1 * fr) (hEm : Em ≤ Cl * r^2)
    (hA : tvA ≤ 2*(P+Em)) (hB : tvB ≤ Cb*r) (ht : tv ≤ tvA + tvB) (htwo : tv ≤ 2) :
    tv ≤ (2*C1+2*Cl+Cb+2)*(fr+r) := by
  have hK : 0 ≤ 2*C1+2*Cl+Cb+2 := by positivity
  by_cases h : r ≤ 1
  · have hsq : r^2 ≤ r := by simpa [pow_two] using mul_le_mul_of_nonneg_left h hr
    have hEm' := hEm.trans (mul_le_mul_of_nonneg_left hsq hl)
    have he : tv ≤ 2*C1*fr + (2*Cl+Cb)*r := by linarith
    nlinarith only [he,mul_nonneg hl hf,mul_nonneg hb hf,mul_nonneg h1 hr,hf,hr]
  · have hle : 1 ≤ fr+r := by linarith
    exact htwo.trans (by nlinarith only [mul_le_mul_of_nonneg_left hle hK,hl,hb,h1])

private theorem path_core (S : CompSetting I α Mα Λ T c Cρ Cℓ) {Cl Cb : ℝ} (hCl : 0 ≤ Cl) (hCb : 0 ≤ Cb)
    (hl : ∫⁻ p, (S.mAct T p : ℝ≥0∞) ∂S.P ≤ ENNReal.ofReal (Cl*((S.N : ℝ)^2*bR S.N^2)))
    {k : ℕ} (hk : k ≤ S.N)
    (hb : tvDist (firstMarginal hk (S.P.map (fun p => fun i => compPaths I T (canonicalField I S.f)
        (fun u : Config S.N × ℝ => u.1) S.delta p i)))
        (Measure.pi fun _ : Fin k => onePathLaw I T S.fIn (canonicalField I S.f) S.W)
      ≤ Cb * Real.sqrt ((k : ℝ)/(S.N : ℝ)^(1/3:ℝ))) :
    tvDist (firstMarginal hk (particleLaw I T (Measure.pi fun _ : Fin S.N => initialMeasure S.fIn) S.W))
      (Measure.pi fun _ : Fin k => onePathLawCem I T S.fIn (canonicalField I S.f) S.W)
    ≤ (2*max c.C 0 + 2*Cl + Cb + 2) *
      (failureRate I S.N + Real.sqrt ((k : ℝ)/(S.N : ℝ)^(1/3:ℝ))) := by
  have : IsProbabilityMeasure S.W := S.hW.isProbabilityMeasure
  have hn : 0 < (S.N : ℝ) := by exact_mod_cast (show 0 < S.N by have := S.hN; omega)
  have hfr := failureRate_nonneg I S.hN
  let P := (S.P {p | S.ζ p ≤ (T : ℝ≥0∞)}).toReal
  let M := (∫⁻ p, (S.mAct T p : ℝ≥0∞) ∂S.P).toReal
  let r := Real.sqrt ((k : ℝ)/(S.N : ℝ)^(1/3:ℝ))
  have hP : P ≤ max c.C 0 * failureRate I S.N := by
    have h := S.hstop.prob.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left c.C 0) hfr))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (le_max_right _ _) hfr))
  have hnB : 0 ≤ (S.N : ℝ)^2 * bR S.N^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hM : M ≤ Cl*((S.N : ℝ)^2*bR S.N^2) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl).trans_eq (ENNReal.toReal_ofReal (mul_nonneg hCl hnB))
  have hden : 0 < (S.N : ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos hn _
  have hNP : (S.N : ℝ)^2*bR S.N^2 = (S.N : ℝ) / (S.N : ℝ)^(1/3:ℝ) := by
    unfold bR
    rw [← Real.rpow_natCast ((S.N : ℝ) ^ (-(2/3:ℝ))) 2, ← Real.rpow_mul hn.le,
      ← Real.rpow_natCast (S.N : ℝ) 2, ← Real.rpow_add hn]
    calc
      _ = (S.N : ℝ) ^ (1 - 1/3 : ℝ) := by norm_num
      _ = _ := by rw [Real.rpow_sub hn, Real.rpow_one]
  have hr2 : r^2 = (k : ℝ)/(S.N : ℝ)^(1/3:ℝ) :=
    Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hden.le)
  have hEm : (k : ℝ)*M/S.N ≤ Cl*r^2 := by
    calc
      _ ≤ (k : ℝ)*(Cl*((S.N : ℝ)^2*bR S.N^2))/S.N := by gcongr
      _ = _ := by rw [hNP,hr2]; field_simp
  exact path_numerics hfr (Real.sqrt_nonneg _) hCl hCb (le_max_right _ _) hP hEm
    (switch_cost_all S k hk) hb (tv_split S hk)
    (tv_le_two_particle I T hk S.fIn (canonicalField I S.f) S.W)

/-- The improved path bound with the exact upstream good-stop statement as input. -/
theorem path_bound_part_of (I : Interaction) (hocc : OccStar) (α Mα Λ : ℝ) (hα : 0 < α)
    (hstopEx : StopExistsStatement I α Mα Λ) : PathBoundStatement I α Mα Λ := by
  obtain ⟨Ts, c, hTs0, hTs1, hcOk, hstop⟩ := hstopEx
  obtain ⟨T1, Cρ, Cℓ, hT10, hT11, hsd⟩ := solution_data I α Mα Λ hα
  refine ⟨min Ts T1, lt_min hTs0 hT10, fun T hT hT0 => ?_⟩
  obtain ⟨Cl,Nl,hl⟩ := labels_bound_note I hocc α Mα Λ T c Cρ Cℓ
  obtain ⟨Cb,Nb,hb⟩ := comp_block_rpow_of I α Mα Λ T c Cρ Cℓ (2/3:ℝ)
    (calA_bound_note I hocc α Mα Λ T c Cρ Cℓ)
  have hExp : (1 : ℝ) - 2/3 = 1/3 := by norm_num
  rw [hExp] at hb
  let N0 := max 3 (max Nl Nb)
  let K := 2*max c.C 0 + 2*max Cl 0 + max Cb 0 + 2
  let d := Real.sqrt (1/(N0 : ℝ)^(1/3:ℝ))
  have hd : 0 < d := Real.sqrt_pos.2 (div_pos one_pos
    (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N0 by dsimp [N0]; omega)) _))
  let C := max K (2/d)
  have hC : 0 < C := (div_pos (by norm_num) hd).trans_le (le_max_right _ _)
  refine ⟨C,hC,fun fIn hfIn f E hsol W hW N hN k hk hk1 => ?_⟩
  have : IsProbabilityMeasure (initialMeasure fIn) := initialMeasure_isProb hfIn
  have : IsProbabilityMeasure W := hW.isProbabilityMeasure
  have hFRate := failureRate_nonneg I hN
  let r := Real.sqrt ((k : ℝ)/(N : ℝ)^(1/3:ℝ))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  by_cases hN0 : N0 ≤ N
  · have hTs : T ≤ Ts := hT0.trans (min_le_left _ _)
    have hT1' : T ≤ T1 := hT0.trans (min_le_right _ _)
    obtain ⟨ζ,hζ⟩ := hstop fIn hfIn W hW N hN
    obtain ⟨hF,hE,hρ,-,hmarg⟩ := hsd T hT hT1' fIn hfIn f E hsol
    let S : CompSetting I α Mα Λ T c Cρ Cℓ :=
      { N := N, hN := hN, fIn := fIn, f := f, W := W, ζ := ζ, hα := hα, hT := hT,
        hT1 := hTs.trans hTs1, hc := hcOk.mono hTs, hfIn := hfIn, hW := hW,
        hsol := ⟨E,hsol⟩, hstop := hζ.mono hTs, hρ := hρ, hF := hF, hE := hE,
        hmarg := fun t ht => hmarg W hW t ht }
    have hNl : Nl ≤ S.N := (le_max_left _ _).trans ((le_max_right _ _).trans hN0)
    have hNb : Nb ≤ S.N := (le_max_right _ _).trans ((le_max_right _ _).trans hN0)
    have hL : (∫⁻ p, (S.mAct T p : ℝ≥0∞) ∂S.P) ≤
         ENNReal.ofReal (max Cl 0 * ((S.N : ℝ)^2 * bR S.N^2)) := by
      refine (hl S hNl T le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hB := (hb S hNb k hk hk1).trans
      (mul_le_mul_of_nonneg_right (le_max_left Cb 0) (Real.sqrt_nonneg _))
    exact (path_core S (le_max_right _ _) (le_max_right _ _) hL hk hB).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hFRate hr))
  · have hdN : 0 < (N : ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos
      (by exact_mod_cast (show 0 < N by omega)) _
    have hdN' : (N : ℝ)^(1/3:ℝ) ≤ (N0 : ℝ)^(1/3:ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (not_le.mp hN0).le) (by norm_num)
    have hdr : d ≤ r := Real.sqrt_le_sqrt
      ((one_div_le_one_div_of_le hdN hdN').trans (div_le_div_of_nonneg_right (by exact_mod_cast hk1) hdN.le))
    change _ ≤ C * (failureRate I N + r)
    calc
      _ ≤ 2 := tv_le_two_particle I T hk fIn (canonicalField I f) W
      _ = (2/d)*d := (div_mul_cancel₀ _ hd.ne').symm
      _ ≤ C*r := mul_le_mul (le_max_right _ _) hdr hd.le hC.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hC.le


/-- The improved path-law statement, using the checked exits for both signs. -/
theorem path_bound_part (I : Interaction) (hang : AngularStatement) (hocc : OccStar)
    (α Mα Λ : ℝ) (hα : 0 < α) : PathBoundStatement I α Mα Λ :=
  path_bound_part_of I hocc α Mα Λ hα
    (stop_exists_of (exit_total_of (fun l0 C0 α Mα Λ hα => exit_V l0 C0 α Mα Λ hα)
      (fun l0 C0 => exit_Q l0 C0) (fun l0 C0 => exit_M l0 C0) (exit_R_attractive_all I))
      hang α Mα Λ hα)

end VPFPChaos.Endgame
