module
public import ChaosF.Section5.Proofs.LightFarEventCore
public import ChaosF.Level1.Proofs.FarCover

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset CoulombCutoff
open scoped ENNReal

/-- Apply the proven Level1 separated-tuple estimate with the
unrounded center count and the Bernstein parameter for a single
far shell. All sample points (not only retained receiver labels)
are used in the row. -/
theorem light_far_grid_probability {N : ℕ} (hN : 0<N)
    {Γ : Type*} [Fintype Γ] (pos : Γ→Pos)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (A : Γ→Phase→Pos)
    (hA : ∀ γ,Measurable (A γ))
    (a p y B C ℓ ρ : ℝ) (ha : 0<a) (hp : 1≤p) (hy : 0<y) (hy1 : y≤1)
    (hB : 0<B) (hC : 0<C) (hℓ : 0≤ℓ) (hρ : 2*ℓ<ρ)
    (hcap : ∀ γ z,‖A γ z‖≤C/((N:ℝ)*y^2))
    (hloc : ∀ γ z,A γ z≠0→‖z.1-pos γ‖≤ℓ)
    (hvar : ∀ γ,(N:ℝ)*∫ z,‖A γ z‖^2 ∂μ≤C/((N:ℝ)*y))
    (hmean : ∀ γ,‖∫ z,A γ z ∂μ‖≤C*y/(2*(N:ℝ))) :
    let lam := min ((N:ℝ)*y*B^2) ((N:ℝ)*y^2*B)/(1000*C)
    6*(Fintype.card Γ:ℝ) ≤ Real.exp (lam/2) →
    2*(a+2)*p/lam*y^3 ≤ 1 →
    ∃ G : Set (Fin N→Phase),MeasurableSet G ∧
      (Measure.pi fun _ : Fin N=>μ) Gᶜ≤ENNReal.ofReal (Real.exp (-a*p)) ∧
      ∀ w∈G,∃ M : Finset Γ,(M.card:ℝ) ≤
        2000*C*(a+2)*p*(1/((N:ℝ)*y*B^2)+1/((N:ℝ)*y^2*B)) ∧
        ∀ i,(∀ j∈M,ρ<‖pos i-pos j‖)→
          ‖∑ k : Fin N,(A i (w k)-∫ z,A i z ∂μ)‖≤B := by
  intro lam hΓ hsmall
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  obtain ⟨hlam,hthr⟩ := light_far_threshold (N:ℝ) y B C hNR hy hB hC
  let P := Measure.pi fun _ : Fin N=>μ
  let field := fun w : Fin N→Phase => fun i=>∑ k : Fin N,(A i (w k)-∫ z,A i z ∂μ)
  have htest (n : ℕ) (hnEq : n=⌈2*(a+2)*p/lam⌉₊) (hn : 1≤n) :
      let Bad := fun w : Fin N→Phase=>Finset.univ.filter (fun γ=>B < ‖field w γ‖)
      P {w | ¬∃ M⊆Bad w,M.card<n ∧ ∀ i∈Bad w,∃ j∈M,‖pos i-pos j‖≤ρ}
      ≤ ENNReal.ofReal (6*(6*(Fintype.card Γ:ℝ))^n*Real.exp (-(n*lam))) := by
    have hn' : (n:ℝ) ≤ 1+2*(a+2)*p/lam := by
      rw [hnEq]
      exact (Nat.ceil_lt_add_one (by positivity : 0≤2*(a+2)*p/lam)).le.trans_eq (by ring)
    have hm := light_far_tuple_mean a p lam y (1/(N:ℝ)) C hy hy1
      (by positivity) hC.le hsmall n hn'
    have hm' : (n:ℝ)*(C*y/(2*(N:ℝ)))≤C/((N:ℝ)*y^2) := by
      convert hm using 1 <;> ring
    exact far_cover_probability_proof hn pos μ A hA
      (by positivity) hcap hloc hρ hℓ hvar (by positivity) hmean hm' hlam hthr
  obtain ⟨G,hG,hPG,hall⟩ := light_far_grid_event_of P pos field a p lam ρ B ha hp hlam hΓ htest
  refine ⟨G,hG,hPG,?_⟩
  intro w hw
  obtain ⟨M,hM,he⟩ := hall w hw
  refine ⟨M,hM.trans ?_,he⟩
  have hr := light_far_reciprocal (N:ℝ) y B hNR hy hB
  have hmin : 0<min ((N:ℝ)*y*B^2) ((N:ℝ)*y^2*B) :=
    lt_min (by positivity) (by positivity)
  calc
    _ = (2000*C*(a+2)*p)*(1/min ((N:ℝ)*y*B^2) ((N:ℝ)*y^2*B)) := by
      unfold lam
      field_simp [hmin.ne',hC.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)

end ChaosF.Proofs
