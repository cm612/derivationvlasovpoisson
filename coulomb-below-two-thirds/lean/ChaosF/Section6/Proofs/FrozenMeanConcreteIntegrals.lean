module
public import ChaosF.Section6.Proofs.FrozenMeanWeightedPair
public import ChaosF.Section6.Proofs.FrozenMeanFieldIntegral
public import ChaosF.Section6.Proofs.FrozenMeanTimeBudget
public import ChaosF.Section6.Proofs.FrozenMeanCorrectionSum

@[expose] public section
namespace ChaosF.S6
open Set Metric MeasureTheory ChaosF.Proofs
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- The fixed other sources retain their coarse row estimates after
clipping their offsets, and this estimate is uniform in their marks. -/
theorem frozen_concrete_force_integrals {F : Pred} {N : ℕ} (s t : ℝ) (Zh : Config N)
    (ξ : Fin N → Pos) (hξ : ∀ k, ‖ξ k‖ ≤ 1) (i j : Fin N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (ht : t∈Icc s F.θ) (hR : 0<scRf N) (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (H : ℝ) (hH : 0 ≤ H)
    (hX : ∀ u∈Icc s F.θ, ContDiff ℝ 2 (frozenLeftPath F (N:=N) s (Zh i) u) ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 (frozenLeftPath F (N:=N) s (Zh i) u) x‖ ≤ H*scRf N^2) :
    let U := ball (0:Pos) 3
    let X := frozenLeftPath F (N:=N) s (Zh i)
    let S := (Finset.univ.erase i).erase j
    let Y := fun k u => (F.path s (shift Zh ξ) k u).1
    let B := ∑ k∈S, F.Bw s Zh (Icc F.α F.θ) i k
    let f := fun x => charge N • ∑ k∈S, ∫ u in Ioc s t, (t-u) • F.KR (X u x-Y k u)
    let g := fun x => charge N • ∑ k∈S, ∫ u in Ioc s t, (t-u) • F.KR (frozenTangent X u x-Y k u)
    let C := (9*H)*(max 0 (Bs 2)*10^4*2+max 0 (Bs 1)*10^3)
    ContDiffOn ℝ ∞ₛ g U ∧
    (∀ x∈U, ∀ n, 1 ≤ n → ‖iteratedFDeriv ℝ n g x‖ ≤ max 0 (Bs n)*2^n*10^3*scRf N*B) ∧
    ∀ x∈U, DifferentiableAt ℝ f x ∧
      ‖f x-g x‖ ≤ C*scRf N^2*B ∧ ‖fderiv ℝ f x-fderiv ℝ g x‖ ≤ C*scRf N^2*B := by
  let μ := volume.restrict (Ioc s t)
  letI : IsFiniteMeasure μ := ⟨by simp [μ,measure_Ioc_lt_top]⟩
  let V := fun u : ℝ => t-u
  let X := frozenLeftPath F (N:=N) s (Zh i)
  let U := ball (0:Pos) 3
  let S := (Finset.univ.erase i).erase j
  let Z := shift Zh ξ
  let Y (k : Fin N) (u : ℝ) := (F.path s Z k u).1
  let Y₀ (k : Fin N) (u : ℝ) := (F.path s Zh k u).1
  let b (k : Fin N) := ∫ u, V u*((scRf N+‖X u 0-Y₀ k u‖)^3)⁻¹ ∂μ
  let B := ∑ k∈S, F.Bw s Zh (Icc F.α F.θ) i k
  let r := scRf N
  let C := (9*H)*(max 0 (Bs 2)*10^4*2+max 0 (Bs 1)*10^3)
  have hμ : ∀ᵐ u ∂μ, u∈Icc s F.θ := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact ae_of_all _ fun u hu => ⟨hu.1.le,hu.2.trans ht.2⟩
  have hV : Integrable V μ := ((continuous_const.sub continuous_id).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hV₀ : ∀ᵐ u ∂μ, 0 ≤ V u := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact ae_of_all _ fun u hu => sub_nonneg.mpr hu.2
  let τ u := RepulsiveChaos.tpClamp F.E.T u
  have hτeq (u : ℝ) (hu : u∈Icc s F.θ) : τ u=u :=
    RepulsiveChaos.tpClamp_of_mem ⟨h.ok.start.trans (h.mem.1.trans hu.1),hu.2.trans h.ok.stop⟩
  have hWin (u : ℝ) (hu : u∈Icc 0 F.E.T) : u∈paddedWindow F.E.T pad :=
    ⟨by linarith [h.env.data.pad_pos,hu.1],by linarith [h.env.data.pad_pos,hu.2]⟩
  have hsw := hWin s ⟨h.ok.start.trans h.mem.1,h.mem.2.trans h.ok.stop⟩
  have hPath (Z' : Config N) (k : Fin N) :
      Continuous (fun u => (F.path s Z' k (τ u)).1) :=
    (h.env.flow.joint_continuous.comp_continuous
      ((RepulsiveChaos.tpClamp_continuous _).prodMk (continuous_const.prodMk continuous_const))
      (fun u => ⟨hWin _ (RepulsiveChaos.tpClamp_mem h.env.data.T_pos.le _),hsw,mem_univ _⟩)).fst
  let f (k : Fin N) (x : Pos) := ∫ u, V u • F.KR (X u x-Y k u) ∂μ
  let g (k : Fin N) (x : Pos) := ∫ u, V u • F.KR (frozenTangent X u x-Y k u) ∂μ
  have hp (k : Fin N) := frozen_weighted_pair s P Bs T pad Cf cf h (Zh i) hexp hR μ hμ
    (Y k ∘ τ) (Y₀ k ∘ τ) (hPath Z k) (hPath Zh k).measurable V
    (measurable_const.sub measurable_id) hV₀ hV H hH
    (fun u hu => by simp only [Function.comp_apply,hτeq u hu]; exact
      (norm_fst_le _).trans (guard_single_shift s P Bs T pad Cf cf h hexp Zh ξ hξ k u
        ⟨h.mem.1.trans hu.1,hu.2⟩)) hX
  have heq (k : Fin N) (p : ℝ → Pos) :
      (∫ u, V u • F.KR (p u-Y k (τ u)) ∂μ) =
      ∫ u, V u • F.KR (p u-Y k u) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hμ] with u hu
    rw [hτeq u hu]
  have hEqf (k : Fin N) : (fun x => ∫ u, V u • F.KR (X u x-(Y k ∘ τ) u) ∂μ)=f k :=
    funext fun x => heq k (fun u => X u x)
  have hEqg (k : Fin N) : (fun x => ∫ u, V u • F.KR (frozenTangent X u x-(Y k ∘ τ) u) ∂μ)=g k :=
    funext fun x => heq k (fun u => frozenTangent X u x)
  have hEqb (k : Fin N) :
      (∫ u, V u*((r+‖X u 0-(Y₀ k ∘ τ) u‖)^3)⁻¹ ∂μ)=b k := by
    apply integral_congr_ae
    filter_upwards [hμ] with u hu
    simp only [Function.comp_apply,hτeq u hu,r]
  have hp' (k : Fin N) :
      ContDiffOn ℝ ∞ₛ (g k) U ∧
      (∀ x∈U, ∀ n, 1≤n → ‖iteratedFDeriv ℝ n (g k) x‖ ≤
        max 0 (Bs n)*2^n*10^3*r*b k) ∧
      ∀ x∈U, DifferentiableAt ℝ (f k) x ∧
        ‖f k x-g k x‖ ≤ C*r^2*b k ∧
        ‖fderiv ℝ (f k) x-fderiv ℝ (g k) x‖ ≤ C*r^2*b k := by
    let fc := fun x => ∫ u, V u • F.KR (X u x-(Y k ∘ τ) u) ∂μ
    let gc := fun x => ∫ u, V u • F.KR (frozenTangent X u x-(Y k ∘ τ) u) ∂μ
    let bc := ∫ u, V u*((r+‖X u 0-(Y₀ k ∘ τ) u‖)^3)⁻¹ ∂μ
    have hh : ContDiffOn ℝ ∞ₛ gc U ∧
      (∀ x∈U, ∀ n, 1≤n → ‖iteratedFDeriv ℝ n gc x‖ ≤ max 0 (Bs n)*2^n*10^3*r*bc) ∧
      ∀ x∈U, DifferentiableAt ℝ fc x ∧
        ‖fc x-gc x‖ ≤ (9*H*(max 0 (Bs 1)*10^3))*r^2*bc ∧
        ‖fderiv ℝ fc x-fderiv ℝ gc x‖ ≤ C*r^2*bc := hp k
    have hh' := hh
    change _ at hh'
    rw [show fc=f k from hEqf k,show gc=g k from hEqg k,show bc=b k from hEqb k] at hh'
    refine ⟨hh'.1,hh'.2.1,fun x hx => ?_⟩
    obtain ⟨hd,hv,hd'⟩ := hh'.2.2 x hx
    refine ⟨hd,hv.trans ?_,hd'⟩
    have hb : 0 ≤ b k := by
      apply integral_nonneg_of_ae
      exact hV₀.mono fun u hu => mul_nonneg hu (inv_nonneg.mpr (pow_nonneg (by positivity) _))
    unfold C
    gcongr
    have hcc : 0 ≤ max 0 (Bs 2)*10^4*2 := by positivity
    nlinarith [mul_nonneg hH hcc]
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hB : charge N * ∑ k∈S,b k ≤ B := by
    unfold B
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hh := frozen_time_budget s t Zh P Bs T pad Cf cf h ht hR i k
    have he (u : ℝ) : X u 0-Y₀ k u = (F.rel s Zh i k u).1 := by
      unfold X frozenLeftPath Y₀ Pred.rel Pred.path
      simp
    simpa [b,μ,V,he,r] using hh
  have hg := frozen_correction_sum S U isOpen_ball (charge N) hq f g b (C*r^2)
    (fun k _ => (hp' k).1) (fun k _ x hx => (hp' k).2.2 x hx |>.1)
    (fun k _ x hx => (hp' k).2.2 x hx |>.2)
    (fun n => max 0 (Bs n)*2^n*10^3*r) (fun k _ => (hp' k).2.1)
  refine ⟨hg.1,?_ ,?_⟩
  · intro x hx j hj
    exact (hg.2.1 x hx j hj).trans (mul_le_mul_of_nonneg_left hB (by positivity))
  · intro x hx
    obtain ⟨hd,hv,hd'⟩ := hg.2.2 x hx
    exact ⟨hd,hv.trans (mul_le_mul_of_nonneg_left hB (by positivity)),
      hd'.trans (mul_le_mul_of_nonneg_left hB (by positivity))⟩

end ChaosF.S6
