module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Gen.KernelPiece
public import ChaosF.Section5.Proofs.CanonLargeRows
public import ChaosF.Section5.Proofs.CanonSmallMoments
public import ChaosF.Section5.Proofs.CanonOmit

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory CoulombCutoff RepulsiveChaos
open scoped ENNReal

/-- The two test kernels are exactly the charged weighted time
integrals; this equality retains the original statements' primitiveBS. -/
lemma canon_prim_weight (E : Env) (N : ℕ) (t : ℝ) (hτ : 0<scTau N)
    (b : Bool) (K : Pos → Pos) (z z' : Phase) :
    (if b then scTau N*primitiveBS E.s E.f E.φ K N (scTau N) t z z' else
      primitivePS E.s E.f E.φ K N (scTau N) t z z')=
      charge N*gen_pcI E.s E.f E.φ K t (scTau N) (canonWeight (scTau N) b) z z' := by
  cases b
  · rfl
  · simp only [ite_true,primitiveBS,gen_pcI,canonWeight,one_mul,integral_const_mul]
    field_simp

set_option maxHeartbeats 700000 in
/-- Simultaneous omission for both small-distance weighted primitives.
The constants precede any choice of the later omission budget. -/
theorem canon_small_rows (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad C c a : ℝ) (ha : 0<a) :
    ∃ C₀ : ℝ,0<C₀ ∧ ∃ m N₀ : ℕ,∀ E : Env,E.Good pad C c → E.T=T →
      ∀ N : ℕ,N₀≤N → 2≤N → ∀ K : Pos → Pos,ContDiff ℝ (⊤:ℕ∞) K →
      (∃ g : ℝ → ℝ,∀ x,K x=g ‖x‖ • x) →
      (∀ j : ℕ,∀ x,‖iteratedFDeriv ℝ j K x‖≤Bs j*(scRho N+‖x‖)^(-(2+(j:ℝ)))) →
      ∀ t∈Icc 0 T,∃ G : Set (Config N),SampleGood a 1 (productLaw E.f t N) G ∧
      ∀ Z∈G,∃ D : Finset (Fin N),(D.card:ℝ)≤C₀*logScale N^m*likelihoodScale N ∧
        ∀ b : Bool,
          let H := fun z z'=>charge N*gen_pcI E.s E.f E.φ (radialForce χ (radialForce χ K (scTau N)) (canonR N))
            t (scTau N) (canonWeight (scTau N) b) z z'
          (∀ i,∑ j ∈ Dᶜ.erase i,|H (Z i) (Z j)|≤(N:ℝ)^(-1000*eta)*(scH N/muPlus (scH N) N)) ∧
          ∀ i j,|H (Z i) (Z j)|≤C₀*(charge N/scRho N) := by
  obtain ⟨M,hM,N₁,hMom⟩ := canon_small_moments χ hχ Bs T pad C c
  obtain ⟨Co,hCo,m,N₂,hO⟩ := canon_omit_rows (α:=Phase) a (2*M) ha (by positivity)
  obtain ⟨N₃,hWin⟩ := canonR_window
  let C₀ := max Co M
  refine ⟨C₀,hCo.trans_le (le_max_left _ _),m,max N₁ (max N₂ N₃),?_⟩
  intro E hE hT N hN h2 K hK hKr hKb t ht
  let τ := scTau N
  let ρ := scRho N
  let R := canonR N
  let q := charge N
  let p := likelihoodScale N
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hτ : 0<τ := Real.rpow_pos_of_pos hn _
  have hρ : 0<ρ := Real.rpow_pos_of_pos hn _
  have hR : 0<R := Real.rpow_pos_of_pos hn _
  have hq : 0<q := inv_pos.mpr hn
  have hp : 0<p := Real.rpow_pos_of_pos hn _
  have hL : 0≤logScale N := zero_le_one.trans (mid_logScale_one_le N h2)
  obtain ⟨hρR,hRτ⟩ := hWin N (by omega) h2
  have he := canon_nested_radial χ hχ K R τ hR hτ hRτ
  let F := fun b z z'=>gen_pcI E.s E.f E.φ (radialForce χ K R) t τ (canonWeight τ b) z z'
  let U := fun z z'=>q*(|F false z z'|+|F true z z'|)
  have hF (b : Bool) : Measurable (Function.uncurry (F b)) ∧
      (∀ z z',|F b z z'|≤M/ρ) ∧
      ∀ z,Integrable (F b z) (markLaw E.f t) ∧ (∫ z',|F b z z'| ∂markLaw E.f t)≤M*τ*R :=
    hMom E hE hT N (by omega) h2 t ht R hρR (by linarith) K hK hKr hKb
      (canonWeight τ b) (canonWeight_cont τ b) (canonWeight_bound hτ b)
  have hUm : Measurable (Function.uncurry U) := measurable_const.mul ((hF false).1.abs.add (hF true).1.abs)
  have hUb (z z' : Phase) : 0≤U z z' ∧ U z z'≤(2*M)*q/ρ := by
    refine ⟨by unfold U; positivity,?_⟩
    exact (mul_le_mul_of_nonneg_left (add_le_add ((hF false).2.1 z z') ((hF true).2.1 z z')) hq.le).trans_eq (by ring)
  have hUr (z : Phase) : (N:ℝ)*(∫ z',U z z' ∂markLaw E.f t)≤(2*M)*τ*R := by
    unfold U
    rw [integral_const_mul,integral_add ((hF false).2.2 z).1.abs ((hF true).2.2 z).1.abs]
    have he : (N:ℝ)*q=1 := by unfold q charge; field_simp
    rw [← mul_assoc,he,one_mul]
    exact (add_le_add ((hF false).2.2 z).2 ((hF true).2.2 z).2).trans_eq (by ring)
  have htW : t∈paddedWindow E.T pad := by rw [hT]; exact ⟨by linarith [ht.1,hE.data.pad_pos],by linarith [ht.2,hE.data.pad_pos]⟩
  haveI : IsProbabilityMeasure (markLaw E.f t) := (dns_markLaw_facts hE.data.toDensData t htW).1
  obtain ⟨D,G,hGm,hGp,hRows⟩ := hO N (by omega) h2 (markLaw E.f t) U hUm hUb hUr
  refine ⟨G,⟨hGm,?_⟩,?_⟩
  · change (Measure.pi fun _ : Fin N=>markLaw E.f t) Gᶜ≤_
    simpa only [one_mul] using hGp
  intro Z hZ
  obtain ⟨hD,hrow⟩ := hRows Z hZ
  refine ⟨D Z,hD.trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hp.le
  intro b
  change (∀ i,∑ j ∈ (D Z)ᶜ.erase i,|q*gen_pcI E.s E.f E.φ (radialForce χ (radialForce χ K τ) R) t τ (canonWeight τ b) (Z i) (Z j)|≤_) ∧ _
  rw [he]
  have hdom (z z' : Phase) : |q*F b z z'|≤U z z' := by
    rw [abs_mul,abs_of_pos hq]
    unfold U
    apply mul_le_mul_of_nonneg_left _ hq.le
    cases b
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  refine ⟨fun i=>(Finset.sum_le_sum (fun j _=>hdom (Z i) (Z j))).trans (hrow i),?_⟩
  intro i j
  rw [abs_mul,abs_of_pos hq]
  exact (mul_le_mul_of_nonneg_left ((hF b).2.1 (Z i) (Z j)) hq.le).trans
    ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_max_right Co M) hρ.le) hq.le).trans_eq (by ring))

end ChaosF.Proofs
