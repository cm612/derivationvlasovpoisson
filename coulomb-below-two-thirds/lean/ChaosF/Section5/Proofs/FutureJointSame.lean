module
public import ChaosF.Section5.Proofs.FutureJointKernel
public import ChaosF.Section5.Proofs.FutureJointTuple
public import ChaosF.Section5.Proofs.FutureJointShort

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter ChaosF.S3

/-- Same-label joint test switches to the past encounter when the
future dwell does not fit in the full future horizon. -/
noncomputable def futureJointSameKernel (E : Env) (t₀ h τ y r u : ℝ) (k x : Phase) : ℝ :=
  if r/(8*u)≤τ then futureJointKernel E t₀ (2*h) (2*τ) y r u (2*u) k k x
  else futureOneKernel E t₀ (2*h) y u true true k x

theorem future_joint_same_kernel_meas {E : Env} {pad Cf cf t₀ h τ : ℝ}
    (hE : E.Good pad Cf cf) (ht₀ : t₀∈paddedWindow E.T pad) (hh : 0≤h) (hτ : h≤τ)
    (hW : ∀ w∈Icc (-(2*h)) (2*τ),t₀+w∈paddedWindow E.T pad)
    (y r u : ℝ) : Measurable (Function.uncurry (futureJointSameKernel E t₀ h τ y r u)) := by
  unfold Function.uncurry
  unfold futureJointSameKernel
  split
  · have hm := future_joint_kernel_meas hE ht₀ (by positivity : 0≤2*h) (by linarith : 0≤2*τ) hW y r u (2*u)
    have he : Measurable (fun p : Phase×Phase=>(p.1,p.1,p.2)) := by fun_prop
    change Measurable ((fun p : Phase×Phase×Phase=>futureJointKernel E t₀ (2*h) (2*τ) y r u (2*u) p.1 p.2.1 p.2.2) ∘
      (fun p : Phase×Phase=>(p.1,p.1,p.2)))
    exact hm.comp he
  · exact (future_one_kernel_facts hE ht₀ (by positivity : 0≤2*h)
      (fun w hw=>hW w ⟨hw.1,by linarith [hw.2]⟩) y u true true).1

theorem future_joint_same_kernel_bounds (E : Env) (t₀ h τ y r u : ℝ) (x z : Phase) :
    0≤futureJointSameKernel E t₀ h τ y r u x z ∧ futureJointSameKernel E t₀ h τ y r u x z≤1 := by
  unfold futureJointSameKernel
  split
  · exact future_joint_kernel_bounds E t₀ (2*h) (2*τ) y r u (2*u) x x z
  · unfold futureOneKernel; split <;> norm_num

/-- Conditional pair mass in both same-label regimes. y≤hu and h≤τ
are the geometric input for the short-future case. -/
theorem future_joint_same_kernel_mean (T pad Cf cf : ℝ) (hp : 0<pad) (hT : 0<T) (hcf : 0<cf) :
    ∃ C d₀ : ℝ,0<C ∧ 0<d₀ ∧ ∀ E : Env,E.Good pad Cf cf → E.T=T →
      ∀ t₀∈Icc 0 T,∀ h τ : ℝ,0<h → h≤τ → 2*h+2*τ≤d₀ →
      (∀ w∈Icc (-(2*h)) (2*τ),t₀+w∈paddedWindow T (pad/2)) →
      ∀ (k : Phase) (y r u : ℝ),0<y → 0<r → 0<u → y≤h*u →
        (∫ x,futureJointSameKernel E t₀ h τ y r u k x ∂markLaw E.f t₀)≤
          C*(min y r)^2*max y r*u^3 := by
  obtain ⟨C,d₀,hC,hd₀,h⟩ := future_joint_kernel_mean T pad Cf cf hp hT
  obtain ⟨D,hD,hshort⟩ := future_joint_short T pad Cf cf hp hT hcf
  refine ⟨2*C+D,d₀,by positivity,hd₀,?_⟩
  intro E hE hET t₀ ht₀ h' τ hh hτ hd hW k y r u hy hr hu hyu
  have hτ0 : 0≤τ := hh.le.trans hτ
  by_cases hlong : r/(8*u)≤τ
  · simp only [futureJointSameKernel,if_pos hlong]
    have hh' := h E hE hET t₀ ht₀ (2*h') (2*τ) (by positivity) (by positivity) hd hW k k y r u (2*u) hy hr hu (by positivity)
    exact hh'.trans (by
      calc
        _ = (2*C)*(min y r)^2*max y r*u^3 := by ring
        _ ≤ _ := by gcongr; linarith)
  · simp only [futureJointSameKernel,if_neg hlong]
    have hshort' : τ*(8*u)<r := (lt_div_iff₀ (by positivity : 0<8*u)).mp (lt_of_not_ge hlong)
    have hhu : h'*u≤τ*u := mul_le_mul_of_nonneg_right hτ hu.le
    have hyR : y≤r := by nlinarith only [hyu,hhu,hshort',mul_nonneg hτ0 hu.le]
    have hHR : (2*h')*u≤r := by nlinarith only [hhu,hshort',mul_nonneg hτ0 hu.le]
    have hh' := hshort E hE hET t₀ ht₀ (2*h') (by positivity) (fun w hw=>hW w ⟨hw.1,by linarith [hw.2]⟩)
      y r u hy hr hu hyR hHR k
    exact hh'.trans (by gcongr; linarith)

end ChaosF.Proofs
