module
public import ChaosF.Section6.Proofs.RestorePairGate
public import ChaosF.Section6.Proofs.RestoreGuarded
public import ChaosF.Section6.Proofs.RestoreWindowIntegral

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal RealInnerProductSpace

/-- Bound the absolute change of pair work using a nonnegative
translation majorant. No integrability of the majorant is needed
at fixed offsets: that is obtained after taking expectations. -/
theorem restore_work_integral {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (Q Q' : Finset (Fin n))
    (ω : Fin n → Pos × Pos) (e : Fin n) (x : Pos × Pos)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (a b : ℝ) (ha : s ≤ a) (hb : b ≤ F.θ)
    (G : Pos → ℝ) (hG : ∀ z, 0 ≤ G z)
    (hg : let i := (M e).1; let j := (M e).2
      let Z := frozenArray Zh M ξ Q ω e x
      let Z' := frozenArray Zh M ξ Q' ω e x
      F.mult s Z i j = 1 ∧ F.mult s Z' i j = 1 ∧ F.coef s Z i j = F.coef s Z' i j)
    (hpoint : ∀ t ∈ Icc a b,
      let i := (M e).1; let j := (M e).2
      let Z := frozenArray Zh M ξ Q ω e x
      let Z' := frozenArray Zh M ξ Q' ω e x
      let z := (F.dz s Z i j t).1
      let w := (F.dz s Z' i j t).1
      |inner ℝ (fineK F.E F.Kt N z-fineK F.E F.Kt N w) (F.coef s Z i j t)| ≤
        (probeTimeSet (F:=F) s Zh i j).indicator
          (fun _ => 4*Cf*min 1 ‖(F.rel s Zh i j F.α).2‖*(G z+G w)) t) :
    let i := (M e).1; let j := (M e).2
    let Z := frozenArray Zh M ξ Q ω e x
    let Z' := frozenArray Zh M ξ Q' ω e x
    ENNReal.ofReal |F.Xval s Zh (Icc a b) M ξ Q (Function.update ω e x) e -
      F.Xval s Zh (Icc a b) M ξ Q' (Function.update ω e x) e| ≤
        ENNReal.ofReal (charge N*(4*Cf*min 1 ‖(F.rel s Zh i j F.α).2‖)) *
        ∫⁻ t in Icc a b ∩ probeTimeSet (F:=F) s Zh i j,
          ENNReal.ofReal (G ((F.dz s Z i j t).1)+G ((F.dz s Z' i j t).1)) := by
  classical
  dsimp only
  let J := Icc a b
  let i := (M e).1
  let j := (M e).2
  let Z := frozenArray Zh M ξ Q ω e x
  let Z' := frozenArray Zh M ξ Q' ω e x
  let z (t : ℝ) := (F.dz s Z i j t).1
  let w (t : ℝ) := (F.dz s Z' i j t).1
  let D := fineK F.E F.Kt N
  let H := probeTimeSet (F:=F) s Zh i j
  let B := 4*Cf*min 1 ‖(F.rel s Zh i j F.α).2‖
  let f (t : ℝ) := inner ℝ (D (z t)) (F.coef s Z i j t)
  let f' (t : ℝ) := inner ℝ (D (w t)) (F.coef s Z' i j t)
  have hJ : J ⊆ Icc s F.θ := Icc_subset_Icc ha hb
  have hCf := h.env.data.C_pos
  have hB : 0 ≤ B := by unfold B; positivity
  have hcharge : 0 ≤ charge N := by unfold charge; positivity
  have hi : IntegrableOn f J := ((pi_work_integrand_cont s Z P Bs T pad Cf cf h i j).mono hJ).integrableOn_Icc
  have hi' : IntegrableOn f' J := ((pi_work_integrand_cont s Z' P Bs T pad Cf cf h i j).mono hJ).integrableOn_Icc
  have hm : MeasurableSet H := probe_time_meas s Zh P Bs T pad Cf cf h i j
  change ENNReal.ofReal |F.mult s Z i j * (charge N * ∫ t in J, f t) -
    F.mult s Z' i j * (charge N * ∫ t in J, f' t)| ≤
      ENNReal.ofReal (charge N*B) * ∫⁻ t in J ∩ H, ENNReal.ofReal (G (z t)+G (w t))
  obtain ⟨hZ,hZ',hc⟩ := hg
  rw [hZ,hZ',one_mul,one_mul,←mul_sub,←integral_sub hi hi',abs_mul,abs_of_nonneg hcharge,
    ENNReal.ofReal_mul hcharge,ENNReal.ofReal_mul hcharge]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let K (t : ℝ) := ENNReal.ofReal B * ENNReal.ofReal (G (z t)+G (w t))
  have hpt (t : ℝ) (ht : t ∈ J) : ENNReal.ofReal |f t-f' t| ≤ H.indicator K t := by
    have hpt' := hpoint t ht
    change |inner ℝ (D (z t)-D (w t)) (F.coef s Z i j t)| ≤
      H.indicator (fun _ => B*(G (z t)+G (w t))) t at hpt'
    have heq : f t-f' t = inner ℝ (D (z t)-D (w t)) (F.coef s Z i j t) := by
      unfold f f'
      rw [←hc,inner_sub_left]
    rw [heq]
    by_cases hh : t ∈ H
    · rw [indicator_of_mem hh] at hpt' ⊢
      change _ ≤ ENNReal.ofReal B * ENNReal.ofReal (G (z t)+G (w t))
      rw [←ENNReal.ofReal_mul hB]
      exact ENNReal.ofReal_le_ofReal hpt'
    · rw [indicator_of_notMem hh] at hpt' ⊢
      exact (ENNReal.ofReal_eq_zero.mpr hpt').le
  exact restore_window_integral volume J H measurableSet_Icc hm (fun t => f t-f' t)
    (hi.sub hi') (fun t => ENNReal.ofReal (G (z t)+G (w t))) (ENNReal.ofReal B)
    ENNReal.ofReal_ne_top hpt

end ChaosF.S6
