module
public import RepulsiveChaos.Step.Rest.PriceMomentAlgebra
public import RepulsiveChaos.Step.Rest.PriceTupleSelection

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

abbrev PriceBin (J : ℕ) := Fin J × Fin J
abbrev SinglePriceIndex (N J : ℕ) := Fin N × Fin N × PriceBin J
abbrev SharedPriceIndex (N J : ℕ) := Fin N × Fin N × Fin N × PriceBin J × PriceBin J
abbrev DisjointPriceIndex (N J : ℕ) := Fin N × Fin N × Fin N × Fin N × PriceBin J × PriceBin J
abbrev PriceIndex (N J : ℕ) := SinglePriceIndex N J ⊕ (SharedPriceIndex N J ⊕ DisjointPriceIndex N J)

/-- The first label is the common root in a shared witness, or the first
endpoint of the first edge otherwise. -/
def priceAnchor {N J : ℕ} : PriceIndex N J → Fin N
  | .inl (i,_,_) => i
  | .inr (.inl (i,_,_,_,_)) => i
  | .inr (.inr (i,_,_,_,_,_)) => i

def priceSupport {N J : ℕ} : PriceIndex N J → Finset (Fin N)
  | .inl (i,j,_) => {i,j}
  | .inr (.inl (i,j,k,_,_)) => {i,j,k}
  | .inr (.inr (i,j,k,l,_,_)) => {i,j,k,l}

theorem priceAnchor_mem {N J : ℕ} (a : PriceIndex N J) : priceAnchor a∈priceSupport a := by
  rcases a with ⟨i,j,b⟩|⟨i,j,k,b,c⟩|⟨i,j,k,l,b,c⟩ <;> simp [priceAnchor,priceSupport]

theorem priceSupport_card {N J : ℕ} (a : PriceIndex N J) : (priceSupport a).card≤4 := by
  rcases a with ⟨i,j,b⟩|⟨i,j,k,b,c⟩|⟨i,j,k,l,b,c⟩
  · change ({i,j} : Finset (Fin N)).card≤4
    have h := Finset.card_insert_le i ({j} : Finset (Fin N))
    simp at h; omega
  · change ({i,j,k} : Finset (Fin N)).card≤4
    have h := Finset.card_insert_le i ({j,k} : Finset (Fin N))
    have h' := Finset.card_insert_le j ({k} : Finset (Fin N))
    simp at h';omega
  · change ({i,j,k,l} : Finset (Fin N)).card≤4
    have h := Finset.card_insert_le i ({j,k,l} : Finset (Fin N))
    have h' := Finset.card_insert_le j ({k,l} : Finset (Fin N))
    have h'' := Finset.card_insert_le k ({l} : Finset (Fin N))
    simp at h'';omega

/-- Dyadic upper endpoints. All bins are positive; invalid bins are disabled. -/
noncomputable def binRadius (δ : ℝ) (N : ℕ) {J : ℕ} (b : PriceBin J) : ℝ :=
  coreRadius δ N*2^(b.1.val+1)
noncomputable def binSpeed (δ : ℝ) (N : ℕ) {J : ℕ} (b : PriceBin J) : ℝ :=
  (coreRadius δ N/spacingD N)*2^(b.2.val+1)

def BinValid (δ : ℝ) (N : ℕ) (A : ℝ) {J : ℕ} (b : PriceBin J) : Prop :=
  binRadius δ N b≤A*logScale N*spacingD N ∧
  binSpeed δ N b≤A*logScale N ∧ binRadius δ N b≤2*spacingD N*binSpeed δ N b

def PriceIndex.Valid (δ : ℝ) (N : ℕ) (A : ℝ) {J : ℕ} : PriceIndex N J → Prop
  | .inl (i,j,b) => i≠j ∧ BinValid δ N A b
  | .inr (.inl (i,j,k,b,c)) => i≠j ∧ i≠k ∧ j≠k ∧ BinValid δ N A b ∧ BinValid δ N A c
  | .inr (.inr (i,j,k,l,b,c)) => i≠j ∧ i≠k ∧ i≠l ∧ j≠k ∧ j≠l ∧ k≠l ∧ BinValid δ N A b ∧ BinValid δ N A c

/-- The raw bin coefficient, independent of positions and the reference law. -/
noncomputable def priceCoeff (δ : ℝ) (N : ℕ) {J : ℕ} : PriceIndex N J → ℝ
  | .inl (_,_,b) => onePrice (charge N) (binRadius δ N b) (binSpeed δ N b)
  | .inr (.inl (_,_,_,b,c)) | .inr (.inr (_,_,_,_,b,c)) =>
    twoPrice (spacingD N) (charge N) (binRadius δ N b) (binSpeed δ N b) (binRadius δ N c) (binSpeed δ N c)

/-- Invalid product witness threshold is eight times the actual cutoff:
upper bin endpoints differ by at most a factor two. -/
def productFlag (δ : ℝ) (N : ℕ) {J : ℕ} : PriceIndex N J → Prop
  | .inl _ => False
  | .inr (.inl (_,_,_,b,c)) | .inr (.inr (_,_,_,_,b,c)) =>
    binRadius δ N b*binRadius δ N c*binSpeed δ N c≤8*logScale N^10*charge N*spacingD N

/-- The model visit kernel: invalid labels or bins contribute zero. The
disjoint case additionally tests initial spatial proximity. -/
noncomputable def priceVisit (δ : ℝ) (N : ℕ) (A : ℝ) {J : ℕ}
    (U : PriceBin J → Phase → Phase → ℝ) (W : Phase → Phase → ℝ)
    (a : PriceIndex N J) (Z : Config N) : ℝ :=
  if PriceIndex.Valid δ N A a then
    match a with
    | .inl (i,j,b) => U b (Z i) (Z j)
    | .inr (.inl (i,j,k,b,c)) => U b (Z i) (Z j)*U c (Z i) (Z k)
    | .inr (.inr (i,j,k,l,b,c)) => U b (Z i) (Z j)*U c (Z k) (Z l)*W (Z i) (Z k)
  else 0

noncomputable def priceValue (δ : ℝ) (N : ℕ) (A : ℝ) {J : ℕ}
    (U : PriceBin J → Phase → Phase → ℝ) (W : Phase → Phase → ℝ) (a : PriceIndex N J) (Z : Config N) : ℝ :=
  priceCoeff δ N a*priceVisit δ N A U W a Z

noncomputable def priceBadFlag (δ : ℝ) (N : ℕ) (A : ℝ) {J : ℕ}
    (U : PriceBin J → Phase → Phase → ℝ) (W : Phase → Phase → ℝ) (a : PriceIndex N J) (Z : Config N) : ℝ :=
  if spacingD N/likelihoodScale δ N<priceCoeff δ N a ∨ productFlag δ N a then priceVisit δ N A U W a Z else 0

noncomputable def priceProductFlag (δ : ℝ) (N : ℕ) (A : ℝ) {J : ℕ}
    (U : PriceBin J → Phase → Phase → ℝ) (W : Phase → Phase → ℝ) (a : PriceIndex N J) (Z : Config N) : ℝ :=
  if productFlag δ N a then priceVisit δ N A U W a Z else 0

theorem priceVisit_measurable {N J : ℕ} (δ A : ℝ) (U : PriceBin J → Phase → Phase → ℝ)
    (W : Phase → Phase → ℝ) (hU : ∀ b,Measurable (Function.uncurry (U b))) (hW : Measurable (Function.uncurry W))
    (a : PriceIndex N J) : Measurable (priceVisit δ N A U W a) := by
  have hm (b : PriceBin J) (i j : Fin N) : Measurable (fun Z : Config N => U b (Z i) (Z j)) :=
    (hU b).comp (show Measurable (fun Z : Config N => (Z i,Z j)) from (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hn (i j : Fin N) : Measurable (fun Z : Config N => W (Z i) (Z j)) :=
    hW.comp (show Measurable (fun Z : Config N => (Z i,Z j)) from (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  unfold priceVisit
  split_ifs with h
  · rcases a with ⟨i,j,b⟩|⟨i,j,k,b,c⟩|⟨i,j,k,l,b,c⟩
    · exact hm b i j
    · exact (hm b i j).mul (hm c i k)
    · exact ((hm b i j).mul (hm c k l)).mul (hn i k)
  · exact measurable_const

theorem priceVisit_range {N J : ℕ} (δ A : ℝ) (U : PriceBin J → Phase → Phase → ℝ)
    (W : Phase → Phase → ℝ) (hU : ∀ b z z',0≤U b z z' ∧ U b z z'≤1) (hW : ∀ z z',0≤W z z' ∧ W z z'≤1)
    (a : PriceIndex N J) (Z : Config N) : 0≤priceVisit δ N A U W a Z ∧ priceVisit δ N A U W a Z≤1 := by
  unfold priceVisit
  split_ifs with h
  · rcases a with ⟨i,j,b⟩|⟨i,j,k,b,c⟩|⟨i,j,k,l,b,c⟩
    · exact hU b _ _
    · exact ⟨mul_nonneg (hU b _ _).1 (hU c _ _).1,mul_le_one₀ (hU b _ _).2 (hU c _ _).1 (hU c _ _).2⟩
    · exact ⟨mul_nonneg (mul_nonneg (hU b _ _).1 (hU c _ _).1) (hW _ _).1,
        mul_le_one₀ (mul_le_one₀ (hU b _ _).2 (hU c _ _).1 (hU c _ _).2) (hW _ _).1 (hW _ _).2⟩
  · norm_num

theorem priceVisit_dep {N J : ℕ} (δ A : ℝ) (U : PriceBin J → Phase → Phase → ℝ)
    (W : Phase → Phase → ℝ) (a : PriceIndex N J) (Z Z' : Config N)
    (h : ∀ i∈priceSupport a,Z i=Z' i) : priceVisit δ N A U W a Z=priceVisit δ N A U W a Z' := by
  unfold priceVisit
  split_ifs with ha
  · rcases a with ⟨i,j,b⟩|⟨i,j,k,b,c⟩|⟨i,j,k,l,b,c⟩
    · dsimp only
      rw [h i (by simp [priceSupport]),h j (by simp [priceSupport])]
    · dsimp only
      rw [h i (by simp [priceSupport]),h j (by simp [priceSupport]),h k (by simp [priceSupport])]
    · dsimp only
      rw [h i (by simp [priceSupport]),h j (by simp [priceSupport]),h k (by simp [priceSupport]),h l (by simp [priceSupport])]
  · rfl

theorem priceCoeff_nonneg {N J : ℕ} (δ : ℝ) (hN : 1≤N) (a : PriceIndex N J) : 0≤priceCoeff δ N a := by
  have hc := coreRadius_pos hN δ
  have hD := spacingD_pos (by omega : 0<N)
  rcases a with ⟨i,j,b⟩|⟨i,j,k,b,c⟩|⟨i,j,k,l,b,c⟩ <;>
    unfold priceCoeff onePrice twoPrice binRadius binSpeed charge <;> positivity

end RepulsiveChaos.StepRest
