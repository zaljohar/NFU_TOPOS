import Holmes.ProtectedSaturation

/-! Conservative grounding of the original source theory. All original
axioms may be universally closed, then renamed to even variable names.
Reflection of a finite proof uses a finite-block permutation, not a
noninjective inverse of the even-name embedding. -/
namespace Holmes.Syntactic.Protected
open Holmes.ModelTheory.ZCSourceSyntax.Relational
open Holmes.Syntactic.Henkin (variableName constantName instanceOf ground)

def rename (f : Nat → Nat) : F → F
  | .eq i j => .eq (f i) (f j)
  | .mem i j => .mem (f i) (f j)
  | .set i => .set (f i)
  | .bot => .bot
  | .imp p q => .imp (rename f p) (rename f q)
  | .all i p => .all (f i) (rename f p)

theorem rename_free (f : Nat → Nat) (p : F) (k : Nat)
    (h : k ∈ freeVars (rename f p)) : ∃ j, j ∈ freeVars p ∧ k = f j := by
  induction p with
  | eq a b =>
    simp [rename,freeVars] at h
    rcases h with h | h
    · exact ⟨a,by simp [freeVars],h⟩
    · exact ⟨b,by simp [freeVars],h⟩
  | mem a b =>
    simp [rename,freeVars] at h
    rcases h with h | h
    · exact ⟨a,by simp [freeVars],h⟩
    · exact ⟨b,by simp [freeVars],h⟩
  | set a => exact ⟨a,by simp [freeVars],by simpa [rename,freeVars] using h⟩
  | bot => simp [rename,freeVars] at h
  | imp p q hp hq =>
    simp only [rename,freeVars,List.mem_append] at h
    rcases h with h | h
    · obtain ⟨j,hj,he⟩ := hp h; exact ⟨j,by simp [freeVars,hj],he⟩
    · obtain ⟨j,hj,he⟩ := hq h; exact ⟨j,by simp [freeVars,hj],he⟩
  | all i p ih =>
    have hh : k ∈ freeVars (rename f p) ∧ k ≠ f i := by simpa [rename,freeVars] using h
    obtain ⟨j,hj,he⟩ := ih hh.1
    have ne : j ≠ i := by intro e; subst j; exact hh.2 he
    exact ⟨j,by simp [freeVars,hj,ne],he⟩

theorem rename_safe (f : Nat → Nat) (hf : ∀ a b, f a = f b → a = b)
    (i j : Nat) (p : F) (h : Safe i j p) : Safe (f i) (f j) (rename f p) := by
  induction p with
  | eq | mem | set | bot => trivial
  | imp p q hp hq => exact ⟨hp h.1,hq h.2⟩
  | all k p ih =>
    rcases h with h | ⟨h,hs⟩
    · exact Or.inl (congrArg f h)
    · exact Or.inr ⟨fun e => h (hf _ _ e),ih hs⟩

theorem rename_subst (f : Nat → Nat) (hf : ∀ a b, f a = f b → a = b)
    (i j : Nat) (p : F) :
    rename f (subst i j p) = subst (f i) (f j) (rename f p) := by
  have aux (k : Nat) : f (replaceName i j k) = replaceName (f i) (f j) (f k) := by
    by_cases e : k = i
    · subst k; simp [replaceName]
    · have en : f k ≠ f i := fun he => e (hf _ _ he)
      simp [replaceName,e,en]
  induction p with
  | eq | mem | set => simp [subst,rename,aux]
  | bot => rfl
  | imp p q hp hq => simp [subst,rename,hp,hq]
  | all k p ih =>
    by_cases e : k = i
    · subst k; simp [subst,rename]
    · have en : f k ≠ f i := fun he => e (hf _ _ he)
      simp [subst,rename,e,en,ih]

theorem rename_proof (f : Nat → Nat) (hf : ∀ a b, f a = f b → a = b)
    {T T' : F → Prop} (hT : ∀ p, T p → T' (rename f p)) {p : F}
    (d : Derives T p) : Derives T' (rename f p) := by
  induction d with
  | theory h => exact .theory (hT _ h)
  | K p q => exact .K _ _
  | S p q r => exact .S _ _ _
  | classical p => exact .classical _
  | allDist i p q => exact .allDist _ _ _
  | allVac i p h =>
    apply Derives.allVac
    intro he
    obtain ⟨j,hj,he⟩ := rename_free f p (f i) he
    have e := hf _ _ he
    subst j
    exact h hj
  | allInst i j p h =>
    change Derives T' (.imp (.all (f i) (rename f p)) (rename f (subst i j p)))
    rw [rename_subst f hf]
    exact .allInst _ _ _ (rename_safe f hf _ _ _ h)
  | eqRefl i => exact .eqRefl _
  | eqSub i j p h =>
    change Derives T' (.imp (.eq (f i) (f j)) (.imp (rename f p) (rename f (subst i j p))))
    rw [rename_subst f hf]
    exact .eqSub _ _ _ (rename_safe f hf _ _ _ h)
  | mp _ _ hd he => exact .mp hd he
  | allIntro i _ ih => exact .allIntro _ ih

theorem rename_comp (f g : Nat → Nat) (p : F) :
    rename f (rename g p) = rename (fun i => f (g i)) p := by
  induction p with
  | eq | mem | set | bot => rfl
  | imp p q hp hq => simp [rename,hp,hq]
  | all i p ih => simp [rename,ih]

theorem rename_id_on_bound (f : Nat → Nat) (p : F)
    (h : ∀ i, i ≤ ReferenceTargetSyntax.nameMax p → f i = i) : rename f p = p := by
  induction p with
  | eq a b => simp [rename,h a (Nat.le_max_left _ _),h b (Nat.le_max_right _ _)]
  | mem a b => simp [rename,h a (Nat.le_max_left _ _),h b (Nat.le_max_right _ _)]
  | set i => simp [rename,h i (Nat.le_refl i)]
  | bot => rfl
  | imp p q hp hq =>
    have h1 := hp (fun i hi => h i (Nat.le_trans hi (Nat.le_max_left _ _)))
    have h2 := hq (fun i hi => h i (Nat.le_trans hi (Nat.le_max_right _ _)))
    simp [rename,h1,h2]
  | all i p ih =>
    have h1 := h i (Nat.le_max_left _ _)
    have h2 := ih (fun j hj => h j (Nat.le_trans hj (Nat.le_max_right _ _)))
    simp [rename,h1,h2]

/-- On [0,2N) put even names in [0,N), odd names in [N,2N).
Outside that block act as the identity. This is globally injective. -/
def undoEven (N k : Nat) : Nat :=
  if k < 2*N then if k % 2 = 0 then k/2 else N+k/2 else k

theorem undoEven_injective (N a b : Nat) (h : undoEven N a = undoEven N b) : a = b := by
  unfold undoEven at h
  split at h <;> split at h <;> try omega
  all_goals (try (split at h)) <;> (try (split at h)) <;> omega

theorem undoEven_left (N i : Nat) (hi : i < N) : undoEven N (variableName i) = i := by
  unfold undoEven variableName
  rw [if_pos (by omega),if_pos (by omega)]
  omega

theorem undo_rename (N : Nat) (p : F) (h : ReferenceTargetSyntax.nameMax p < N) :
    rename (undoEven N) (rename variableName p) = p := by
  rw [rename_comp]
  apply rename_id_on_bound
  intro i hi
  exact undoEven_left N i (Nat.lt_of_le_of_lt hi h)

def EvenTheory (T : F → Prop) : F → Prop := fun q => ∃ p, T p ∧ q = rename variableName p

theorem finite_preimages {T : F → Prop} (L : List F) (h : ∀ q, q ∈ L → EvenTheory T q) :
    ∃ N, ∀ q, q ∈ L → ∃ p, T p ∧ q = rename variableName p ∧
      ReferenceTargetSyntax.nameMax p < N := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons q L ih =>
    obtain ⟨p,hp,he⟩ := h q (by simp)
    obtain ⟨N,hN⟩ := ih (fun a ha => h a (by simp [ha]))
    refine ⟨max N (ReferenceTargetSyntax.nameMax p+1),?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨p,hp,he,Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)⟩
    · obtain ⟨r,hr,he',hm⟩ := hN a ha
      exact ⟨r,hr,he',Nat.lt_of_lt_of_le hm (Nat.le_max_left _ _)⟩

theorem even_con {T : F → Prop} (h : Con T) : Con (EvenTheory T) := by
  intro d
  obtain ⟨L,hL,dL⟩ := finite_axiom_support d
  obtain ⟨N,hN⟩ := finite_preimages L hL
  apply h
  have de := rename_proof (undoEven N) (undoEven_injective N) (T := fun q => q ∈ L) (T' := T)
    (fun q hq => by
      obtain ⟨p,hp,rfl,hm⟩ := hN q hq
      rw [undo_rename N p hm]
      exact hp) dL
  exact de

def closeWith (L : List Nat) (p : F) : F := L.foldr NFUFormula.all p

def closeAll (p : F) : F := closeWith (List.range (ReferenceTargetSyntax.nameMax p+1)) p

theorem free_closeWith (L : List Nat) (p : F) (i : Nat)
    (h : i ∈ freeVars (closeWith L p)) : i ∈ freeVars p ∧ i ∉ L := by
  induction L with
  | nil => exact ⟨h,by simp⟩
  | cons j L ih =>
    have he : i ∈ freeVars (closeWith L p) ∧ i ≠ j := by simpa [closeWith,freeVars] using h
    have hh := ih he.1
    exact ⟨hh.1,by simp [he.2,hh.2]⟩

theorem closeAll_no_free (p : F) (i : Nat) : i ∉ freeVars (closeAll p) := by
  intro h
  obtain ⟨hp,hn⟩ := free_closeWith _ p i h
  exact hn (List.mem_range.mpr (Nat.lt_succ_of_le (free_bound p i hp)))

theorem close_proof {T : F → Prop} {p : F} (d : Derives T p) (L : List Nat) :
    Derives T (closeWith L p) := by
  induction L with
  | nil => exact d
  | cons i L ih => exact .allIntro i ih

theorem bind_axioms {T T' : F → Prop} (h : ∀ p, T p → Derives T' p)
    {p : F} (d : Derives T p) : Derives T' p := by
  induction d with
  | theory ht => exact h _ ht
  | K p q => exact .K p q
  | S p q r => exact .S p q r
  | classical p => exact .classical p
  | allDist i p q => exact .allDist i p q
  | allVac i p hp => exact .allVac i p hp
  | allInst i j p hp => exact .allInst i j p hp
  | eqRefl i => exact .eqRefl i
  | eqSub i j p hp => exact .eqSub i j p hp
  | mp _ _ hd he => exact .mp hd he
  | allIntro i _ ih => exact .allIntro i ih

def ClosedTheory (T : F → Prop) : F → Prop := fun q => ∃ p, T p ∧ q = closeAll p

theorem closed_con {T : F → Prop} (h : Con T) : Con (ClosedTheory T) := by
  intro d
  apply h
  exact bind_axioms (fun q hq => by
    obtain ⟨p,hp,rfl⟩ := hq
    exact close_proof (.theory hp) _) d

theorem ground_variable (p : F) : ground variableName p = rename variableName p := by
  induction p with
  | eq | mem | set | bot => rfl
  | imp p q hp hq => simp [ground,rename,hp,hq]
  | all i p ih =>
    have he : put variableName i (variableName i) = variableName := by
      funext j; by_cases hj : j = i <;> simp [put,hj]
    simp [ground,rename,he,ih]

theorem ground_agree (p : F) (η θ : Nat → Nat)
    (h : ∀ i, i ∈ freeVars p → η i = θ i) : ground η p = ground θ p := by
  induction p generalizing η θ with
  | eq i j => simp [ground,h i (by simp [freeVars]),h j (by simp [freeVars])]
  | mem i j => simp [ground,h i (by simp [freeVars]),h j (by simp [freeVars])]
  | set i => simp [ground,h i (by simp [freeVars])]
  | bot => rfl
  | imp p q hp hq =>
    simp only [ground]
    rw [hp _ _ (fun i hi => h i (by simp [freeVars,hi])),hq _ _ (fun i hi => h i (by simp [freeVars,hi]))]
  | all i p ih =>
    simp only [ground]
    congr 1
    apply ih
    intro j hj
    by_cases he : j = i
    · simp [put,he]
    · simp [put,he,h j (by simp [freeVars,hj,he])]

/-- The alias condition holds for a mixed assignment of even variables
and odd constants. It makes instantiation of the next outer quantifier
compatible with the existing ground operation. -/
def NoAlias (η : Nat → Nat) : Prop := ∀ i j, η j = variableName i → j = i

theorem variable_no_alias : NoAlias variableName := by
  intro i j h; unfold variableName at h; omega

theorem update_constant_no_alias {η : Nat → Nat} (h : NoAlias η) (i n : Nat) :
    NoAlias (put η i (constantName n)) := by
  intro j k he
  by_cases e : k = i
  · subst k
    have bad : constantName n = variableName j := by simpa [put] using he
    unfold constantName variableName at bad; omega
  · exact h j k (by simpa [put,e] using he)

theorem instantiate_one {T : F → Prop} (η : Nat → Nat) (hη : NoAlias η)
    (i n : Nat) (p : F) (d : Proof OddName T (ground η (.all i p))) :
    Proof OddName T (ground (put η i (constantName n)) p) := by
  let θ := put η i (variableName i)
  have hθ : ∀ j, θ j = variableName i → j = i := by
    intro j he
    by_cases e : j = i
    · exact e
    · exact hη i j (by simpa [θ,put,e] using he)
  have dd := Proof.mp (Proof.allInst (variableName i) (constantName n) (ground θ p)
    (Henkin.ground_safe θ p i n)) d
  rw [Henkin.subst_ground p θ i n hθ] at dd
  have he : (fun j => replaceName (variableName i) (constantName n) (θ j)) = put η i (constantName n) := by
    funext j
    by_cases e : j = i
    · simp [θ,put,replaceName,e]
    · have hn : η j ≠ variableName i := fun h => e (hη i j h)
      simp [θ,put,replaceName,e,hn]
  rw [he] at dd
  exact dd

theorem instantiate_list {T : F → Prop} (L : List Nat) (p : F) (σ η : Nat → Nat)
    (hη : NoAlias η) (d : Proof OddName T (ground η (closeWith L p))) :
    Proof OddName T (ground (fun j => if j ∈ L then constantName (σ j) else η j) p) := by
  induction L generalizing η with
  | nil => simpa [closeWith] using d
  | cons i L ih =>
    have d1 := instantiate_one η hη i (σ i) (closeWith L p) d
    have d2 := ih (put η i (constantName (σ i))) (update_constant_no_alias hη i (σ i)) d1
    have he : (fun j => if j ∈ L then constantName (σ j) else put η i (constantName (σ i)) j) =
        (fun j => if j ∈ i::L then constantName (σ j) else η j) := by
      funext j
      by_cases e : j = i
      · subst j; simp [put]
      · by_cases hj : j ∈ L <;> simp [put,e,hj]
    rw [he] at d2
    exact d2

/-- The initial stage has NO free names, so no witness name is reserved. -/
noncomputable def initialStage (T : F → Prop) (h : Con T) : Stage where
  bound := 0
  theory := EvenTheory (ClosedTheory T)
  closed := by
    intro q hq i hi
    obtain ⟨a,ha,rfl⟩ := hq
    obtain ⟨p,hp,rfl⟩ := ha
    obtain ⟨j,hj,_⟩ := rename_free variableName (closeAll p) i hi
    exact False.elim (closeAll_no_free p j hj)
  con := of_con (even_con (closed_con h))

theorem initial_instances {T : F → Prop} (h : Con T) (p : F) (hp : T p) (σ : Nat → Nat) :
    Proof OddName (initialStage T h).theory (instanceOf σ p) := by
  have d : Proof OddName (initialStage T h).theory (rename variableName (closeAll p)) :=
    .theory ⟨closeAll p,⟨p,hp,rfl⟩,rfl⟩
  rw [← ground_variable] at d
  let L := List.range (ReferenceTargetSyntax.nameMax p+1)
  have d1 := instantiate_list L p σ variableName variable_no_alias d
  have he : ground (fun j => if j ∈ L then constantName (σ j) else variableName j) p = instanceOf σ p := by
    apply ground_agree
    intro j hj
    have hm : j ∈ L := List.mem_range.mpr (Nat.lt_succ_of_le (free_bound p j hj))
    simp [hm]
  rw [he] at d1
  exact d1

/-- Intended completeness endpoint for the EXACT original Hilbert Con.
No consistency or semantic assumption for the protected calculus is an
additional hypothesis. Still requires compilation of all proof bodies. -/
noncomputable def certificate_of_con {T : F → Prop} (h : Con T) : Henkin.Certificate T :=
  certificate_of_stage (initialStage T h) T (initial_instances h)

theorem complete {T : F → Prop} (h : Con T) :
    ∃ (U : Type) (point : U) (E : U → U → Prop) (S : U → Prop), Models E S T := by
  let C := certificate_of_con h
  exact ⟨Henkin.Carrier C.saturated,Henkin.cls C.saturated 0,
    Henkin.modelMem C.saturated,Henkin.modelSet C.saturated,Henkin.models_of_certificate C⟩

end Holmes.Syntactic.Protected
