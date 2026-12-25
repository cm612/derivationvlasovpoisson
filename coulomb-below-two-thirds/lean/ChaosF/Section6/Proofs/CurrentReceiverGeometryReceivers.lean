module
public import ChaosF.Section6.Proofs.CurrentBallFamily
public import ChaosF.Section6.Proofs.CurrentBallTransferReceivers
public import ChaosF.Section6.Proofs.CurrentEncounterCount

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S6 ChaosF.S7
open scoped ENNReal

/-- Full geometry test for every adaptive current edge list. The
weights can subsequently be restricted by receiver colour or by
removing exceptional labels, without conditioning on source marks. -/
theorem current_receiver_geometry_on_receivers {F : Pred} {N : ℕ} (L : Restart N) (r U : ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hh : 0<L.I.h) (hpad : L.I.h≤pad/2) (hr : 0<r) (hU : 0<U)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0≤K)
    (hμ : μ≤ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (S Y : Finset ℝ) (d V r₀ : ℝ) (hd : 0≤d) (hV : 0≤V) (hr₀ : 0<r₀)
    (hS : ∀ t∈S,t∈Icc L.I.a L.I.b) (hY : ∀ y∈Y,0<y)
    (hcover : ∀ t∈Icc L.I.a L.I.b,∃ u∈S,|t-u|≤d)
    (hcoverY : ∀ y≥r₀, y≤1→∃ z∈Y,2*y+2*V*d≤z ∧ z≤4*y)
    (m n : ℕ) (hn : 1≤n) :
    let A₀ := 16*K*coarseMassK Cf cf*(r^3+L.I.h*r^2*(U+Cf*L.I.h))
    let W := 2*Real.exp 1*((N:ℝ)^2*A₀)*(1+64*K*coarseMassK Cf cf)+4*(n:ℝ)*m
    let B := (4*(n:ℝ)+1)*m
    ∃ G : Set (Config N),MeasurableSet G ∧
      (Measure.pi fun _ : Fin N=>μ) Gᶜ≤
        (1+(N:ℝ≥0∞)*(S.card:ℝ≥0∞)*(Y.card:ℝ≥0∞))*ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Zh∈G,
        let X := fun i t=>(F.E.φ t L.I.a (Zh i)).1
        ∀ A : Finset (Fin N×Fin N),
          (∀ e∈A,∀ t∈Icc L.I.a L.I.b,∀ u∈Icc L.I.a L.I.b,‖X e.1 t-X e.1 u‖≤V*|t-u|) →
          (∀ l,(A.filter (fun a=>l∈coefPairSupport a)).card≤m) →
          (∀ a∈A,a.1≠a.2 ∧ currentEncounter F L r U Cf (Zh a.1) (Zh a.2)) →
          (A.card:ℝ)≤W ∧
          ∀ t∈Icc L.I.a L.I.b,∀ y≥r₀,∀ x : Pos,
            ((A.filter (fun e=>‖X e.1 t-x‖≤y)).card:ℝ)≤W*y^3+B := by
  intro A₀ W B
  obtain ⟨G₁,hG₁,hPr₁,h₁⟩ := current_encounter_count L r U P Bs T pad Cf cf Λ hF hL hh hpad hr hU μ K hK hμ m n hn
  obtain ⟨G₂,hG₂,hPr₂,h₂⟩ := current_ball_family L r U P Bs T pad Cf cf Λ hF hL hh hpad hr hU μ K hK hμ S Y hS hY m n hn
  refine ⟨G₁∩G₂,hG₁.inter hG₂,?_,?_⟩
  · rw [compl_inter,add_mul,one_mul]
    exact (measure_union_le _ _).trans (add_le_add hPr₁ hPr₂)
  intro Z hZ X A hmod hinc hgood
  have hM := coarseMassK_nonneg Cf cf hF.env.data.C_pos.le
  have hCf := hF.env.data.C_pos.le
  have hm : 0≤A₀ := by unfold A₀; positivity
  let D := 2*Real.exp 1*((N:ℝ)^2*(A₀*(K*coarseMassK Cf cf)))
  let E := 4*(n:ℝ)*m
  have hD : 0≤D := by unfold D; positivity
  have hE : 0≤E := by unfold E; positivity
  have hB : 0≤B := by unfold B; positivity
  have hW : 0≤W := by unfold W; positivity
  have hW₁ : 2*Real.exp 1*((N:ℝ)^2*A₀)+E≤W := by
    unfold W E
    have h := mul_nonneg (show 0≤2*Real.exp 1*((N:ℝ)^2*A₀) by positivity) (show 0≤64*K*coarseMassK Cf cf by positivity)
    nlinarith only [h]
  have hW₂ : 64*D≤W := by
    unfold W D
    nlinarith only [show 0≤2*Real.exp 1*((N:ℝ)^2*A₀) by positivity,hE]
  have hcard : (A.card:ℝ)≤W := (h₁ Z hZ.1 A hinc hgood).trans hW₁
  refine ⟨hcard,?_⟩
  have hgrid (t : ℝ) (ht : t∈S) (y : ℝ) (hy : y∈Y) (k : Fin N) (A' : Finset (Fin N×Fin N))
      (hA' : A'⊆A) (hg : ∀ e∈A',e.1≠k ∧ e.2≠k ∧ ‖X k t-X e.1 t‖≤y) :
      (A'.card:ℝ)≤D*y^3+E := by
    have H := h₂ Z hZ.2 t ht y hy k A'
      (fun l=>(Finset.card_le_card (filter_subset_filter _ hA')).trans (hinc l))
      (fun e he=>⟨(hgood e (hA' he)).1,(hg e he).1,(hg e he).2.1,(hgood e (hA' he)).2,(hg e he).2.2⟩)
    exact H.trans_eq (by unfold D E; ring)
  intro t ht y hy x
  by_cases hy₁ : y≤1
  · have H := current_ball_transfer_on_receivers X S Y L.I.a L.I.b d V r₀ hd hV hr₀ hS hcover hcoverY A m hmod hinc D E hD hE hgrid t ht y hy hy₁ x
    exact H.trans (by
      have h := mul_le_mul_of_nonneg_right hW₂ (pow_nonneg (hr₀.le.trans hy) 3)
      unfold B E at *
      linarith)
  · have hsub : ((A.filter (fun e=>‖X e.1 t-x‖≤y)).card:ℝ)≤A.card := by
      exact_mod_cast Finset.card_le_card (filter_subset _ _)
    have hy₃ : 1≤y^3 := one_le_pow₀ (le_of_not_ge hy₁)
    exact hsub.trans (hcard.trans ((le_mul_of_one_le_right hW hy₃).trans (le_add_of_nonneg_right hB)))

end ChaosF.Proofs
