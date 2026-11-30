import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_101805__k10.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (340282366919372876210990700029485776896 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (18446687727664545792 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (4289233024 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (65160 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 5 → Bool) : Bool := (4289261696 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 4 → Bool) : Bool := (65224 : ℕ).testBit (tableIndex x)
def f_6 (x : Fin 6 → Bool) : Bool := (18446740710381109248 : ℕ).testBit (tableIndex x)
def f_7 (x : Fin 5 → Bool) : Bool := (4293689472 : ℕ).testBit (tableIndex x)
def f_8 (x : Fin 5 → Bool) : Bool := (4293718144 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [6, 3]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩

def okOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem okOpSound (g : Gate) (ok : okOp g = true) : g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [okOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => okOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using okOpSound g passed.1, passed.2⟩

theorem upperHalf : HasCircuitSize 7 f_0 10 :=
  ⟨witness, witnessFit, by decide, by decide +kernel⟩

abbrev WVal := Bool ⊕ ℕ

def evalWVal (w : List Bool) : WVal → Bool
  | .inl b => b
  | .inr idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .inr idx :: rest => idx :: extractWires rest
  | .inl _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .inl c :: rest => (c == b) || hasConst b rest
  | .inr _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.inl false))
  match g.op with
  | .not =>
    match vs.headD (.inl false) with
    | .inl b => (gs', m ++ [.inl (!b)])
    | .inr idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.inr (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.inl false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl true])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.inr (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.inl true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl false])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.inr (n + gs'.length)])
  | _ => (gs', m ++ [.inl false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .inl c else if k < i then .inr k else .inr (k - 1)

def insertBit {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val = i.val then c
    else if h2 : k.val < i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val - 1, by omega⟩

theorem extractWires_length_le (vs : List WVal) : (extractWires vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [extractWires]
  | cons v rest ih =>
    cases v <;> simp only [extractWires, List.length_cons] <;> omega

theorem extractWires_mem {vs : List WVal} {a : ℕ} (h : a ∈ extractWires vs) :
    .inr a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | inl _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | inr idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .inl b ∈ vs) :
    (extractWires vs).length < vs.length := by
  induction vs with
  | nil => simp at hmem
  | cons v r ih =>
    rcases List.mem_cons.1 hmem with rfl | hr
    · simp only [extractWires, List.length_cons]
      have := extractWires_length_le r; omega
    · cases v <;> simp only [extractWires, List.length_cons] <;> have := ih hr <;> omega

theorem hasConst_false_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = true → (vs.map (evalWVal w)).all id = false := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, id_eq, ih h, Bool.and_false]

theorem extractWires_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = false →
    (vs.map (evalWVal w)).all id = ((extractWires vs).map fun idx => w.getD idx false).all id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, id_eq, ih h, Bool.or_true]

theorem extractWires_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = false →
    (vs.map (evalWVal w)).any id = ((extractWires vs).map fun idx => w.getD idx false).any id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, evalWVal, id_eq, extractWires, ih h]

theorem list_getD_append_right {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_of_lt_append {α : Type} (l : List α) (a d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ [a]).getD k d = l.getD k d := by
  rw [list_getD_append_right]
  simp [hk]

theorem evalWVal_append (w : List Bool) (b : Bool) (v : WVal)
    (h : match v with | .inl _ => True | .inr idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | inl c => rfl
  | inr idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .inl _ => True | .inr idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.inl false)))

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ih]
    omega

theorem wires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem validMap_mono {b1 b2 : ℕ} {m : List WVal} (hle : b1 ≤ b2) (h : ValidMap b1 m) : ValidMap b2 m := by
  intro v hv
  have := h v hv
  cases v with
  | inl _ => trivial
  | inr idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.inl false) ∈ m ∨ m.getD k (.inl false) = .inl false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.inl false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.inl false)).map (evalWVal w') := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact heq u

theorem stepGate_len_le (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    (stepGate n acc g).1.length ≤ acc.1.length + 1 := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · cases List.headD _ _ <;> simp
  · simp
  · simp

theorem foldl_stepGate_len_le (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := stepGate_len_le n acc g
    have h2 := ih (stepGate n acc g)
    omega

theorem stepGate_simInv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (w : List Bool) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (hinv : SimInv n x w gs' m) :
    let res := stepGate n (gs', m) g
    SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) res.1 res.2 := by
  rcases hinv with ⟨hfan, hwlen, hvm, heq⟩
  set w' := Circuit.wires ⟨gs', 0⟩ x
  have hw'len : w'.length = n + gs'.length := by rw [wires_length, hx]
  set vs := g.inputs.map (fun u => m.getD u (.inl false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .inl _ => True | .inr idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .inl _ => True | .inr idx => idx < n + gs'.length) →
      (evalWVal w' vnew = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) gs' (m ++ [vnew]) := by
    intro vnew hvnew heval
    refine ⟨hfan, by simp [hwlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact hvm v hm
      · rw [List.mem_singleton.1 hs]; exact hvnew
    · intro k
      rw [list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · exact heq k
      · exact heval.symm
      · rfl
  have hemit : ∀ (gnew : Gate),
      ValidGateOp gnew →
      (gnew.op.eval (gnew.inputs.map fun u => w'.getD u false) = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)])
        (gs' ++ [gnew]) (m ++ [.inr (n + gs'.length)]) := by
    intro gnew hgnew heval
    refine ⟨?_, by simp [hwlen], ?_, ?_⟩
    · intro g0 hg0
      rcases List.mem_append.1 hg0 with h0 | h0
      · exact hfan g0 h0
      · rw [List.mem_singleton.1 h0]; exact hgnew
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact validMap_mono (by simp) hvm v hm
      · rw [List.mem_singleton.1 hs]; simp
    · intro k
      rw [wires_append_singleton, list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · rw [heq k]
        have hvk : match m.getD k (.inl false) with | .inl _ => True | .inr idx => idx < w'.length := by
          rw [hw'len]
          rcases getD_mem_or_const m k with hm | hc
          · exact hvm _ hm
          · rw [hc]; trivial
        exact (evalWVal_append w' _ _ hvk).symm
      · simp only [evalWVal]
        rw [list_getD_append_right, hw'len]
        have hnot : ¬ (n + gs'.length < n + gs'.length) := by omega
        simp only [hnot, ite_false, ite_true]
        exact heval.symm
      · rfl
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs with hcf
    · simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.inl false) with
    | inl b =>
      simpa [hop] using hsame (.inl (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | inr idx =>
      simpa [hop] using hemit ⟨.not, [idx]⟩ ⟨by simp, by simp⟩ (by
        rw [hop, GateOp.eval, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)

theorem stepGate_map_append (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    ∃ v, (stepGate n acc g).2 = acc.2 ++ [v] := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · cases List.headD _ _ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepGate_drops_of_const_in (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.inl false) = .inl b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]

theorem foldl_stepGate_inv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (w : List Bool) (gs' : List Gate) (m : List WVal)
    (hinv : SimInv n x w gs' m) :
    let res := gs.foldl (stepGate n) (gs', m)
    let wf := gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w
    SimInv n x wf res.1 res.2 := by
  induction gs generalizing w gs' m with
  | nil => exact hinv
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    have h1 := stepGate_simInv n x hx w gs' m g hg hinv
    exact ih hrest _ (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 h1

theorem foldl_stepGate_drops (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (u : ℕ) (b : Bool) (gs' : List Gate) (m : List WVal)
    (hu : u < m.length) (hm : m.getD u (.inl false) = .inl b)
    (hused : ∃ g ∈ gs, u ∈ usedInputs g) :
    (gs.foldl (stepGate n) (gs', m)).1.length + 1 ≤ gs'.length + gs.length := by
  induction gs generalizing gs' m with
  | nil => rcases hused with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    obtain ⟨vnew, hvnew⟩ := stepGate_map_append n (gs', m) g
    have hstep_le : (stepGate n (gs', m) g).1.length ≤ gs'.length + 1 := stepGate_len_le n (gs', m) g
    rcases hused with ⟨g0, hg0, hu0⟩
    rcases List.mem_cons.1 hg0 with rfl | hmem
    · have hdrop := stepGate_drops_of_const_in n gs' m g0 hg u hu0 b hm
      have h2 := foldl_stepGate_len_le n rest (stepGate n (gs', m) g0)
      simp only [List.foldl_cons, List.length_cons]
      omega
    · have hu' : u < (stepGate n (gs', m) g).2.length := by rw [hvnew]; simp; omega
      have hm' : (stepGate n (gs', m) g).2.getD u (.inl false) = .inl b := by
        rw [hvnew, getD_of_lt_append _ _ _ u hu, hm]
      have h2 := ih hrest (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 hu' hm' ⟨g0, hmem, hu0⟩
      simp only [Prod.mk.eta] at h2
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem wires_eq_of_unused (i : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hi : i < w1.length)
    (heq : ∀ k, k ≠ i → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · simp; omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem initMap_simInv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    SimInv n (List.ofFn x) (List.ofFn (insertBit i c x)) [] (initMap n i.val c) := by
  refine ⟨by simp, by simp [initMap], ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
    have hkl : k < n + 1 := List.mem_range.1 hk
    dsimp
    split_ifs with h1 h2
    · trivial
    · simp; omega
    · simp at h1; simp; omega
  · intro k
    have hlen_x : (List.ofFn (insertBit i c x)).length = n + 1 := List.length_ofFn
    have hlen_m : (initMap n i.val c).length = n + 1 := by simp [initMap]
    by_cases hk : k < n + 1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_ofFn, initMap, List.getElem_map, List.getElem_range, insertBit]
      by_cases h1 : k = i.val
      · simp [h1, evalWVal]
      · by_cases h2 : k < i.val
        · simp only [h1, h2, dite_false, dite_true, beq_iff_eq, ite_false, ite_true, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · simp only [h1, h2, dite_false, beq_iff_eq, ite_false, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.inl false) = .inl c →
            (l.foldl (stepGate n) a).2.getD i.val (.inl false) = .inl c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.inl false) = .inl c :=
          hpres C.gates ([], initMap n i.val c) (by simp [initMap]; omega) hmi
        rw [← heq_out] at hfin
        rw [hfin] at hout
        cases hout
      rcases hdep with ⟨x0, hne⟩
      have h01 := wires_eq_of_unused i.val C.gates hno
        (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
        (by simp) (by simp; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
        h01 C.output hout_ne
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hdrop : res.1.length + 1 ≤ C.gates.length := by
      have h := foldl_stepGate_drops n C.gates hgs i.val c [] (initMap n i.val c)
        (by simp [initMap]; omega) hmi hused
      simpa [hres_def] using h
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega



theorem hasConst_of_mem {b : Bool} {vs : List WVal} (h : .inl b ∈ vs) : hasConst b vs = true := by
  induction vs with
  | nil => simp at h
  | cons v r ih =>
    rcases List.mem_cons.1 h with rfl | hr
    · simp [hasConst]
    · cases v <;> simp [hasConst, ih hr]

theorem foldl_stepGate_map_len (n : ℕ) (gs : List Gate) (a : List Gate × List WVal) :
    (gs.foldl (stepGate n) a).2.length = a.2.length + gs.length := by
  induction gs generalizing a with
  | nil => simp
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    rw [List.foldl_cons, ih, hv, List.length_append, List.length_singleton, List.length_cons]
    omega

theorem foldl_stepGate_preserves_const (n : ℕ) (gs : List Gate) (a : List Gate × List WVal)
    (u : ℕ) (b : Bool) (hlt : u < a.2.length) (hm : a.2.getD u (.inl false) = .inl b) :
    (gs.foldl (stepGate n) a).2.getD u (.inl false) = .inl b := by
  induction gs generalizing a with
  | nil => exact hm
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    apply ih
    · rw [hv]; simp; omega
    · rw [hv, getD_of_lt_append _ _ _ u hlt, hm]

theorem stepGate_const_out (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (c : Bool)
    (hm : m.getD u (.inl false) = .inl c)
    (hc : (g.op = .and → c = false) ∧ (g.op = .or → c = true)) :
    ∃ b1 : Bool, (stepGate n (gs', m) g).1 = gs' ∧ (stepGate n (gs', m) g).2 = m ++ [.inl b1] := by
  rcases hg with ⟨hop, _⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · have hcf : c = false := hc.1 hop
    subst hcf
    simp only [usedInputs, hop] at hu
    have hmem : .inl false ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst false (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨false, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · have hct : c = true := hc.2 hop
    subst hct
    simp only [usedInputs, hop] at hu
    have hmem : .inl true ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst true (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨true, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      exact ⟨!c, by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm], by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]⟩

theorem list_split_first_used (u : ℕ) (gs : List Gate) (h : ∃ g ∈ gs, u ∈ usedInputs g) :
    ∃ pre g post, gs = pre ++ g :: post ∧ (∀ g0 ∈ pre, u ∉ usedInputs g0) ∧ u ∈ usedInputs g := by
  induction gs with
  | nil => rcases h with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    by_cases hgu : u ∈ usedInputs g
    · exact ⟨[], g, rest, rfl, by simp, hgu⟩
    · have hrest : ∃ g0 ∈ rest, u ∈ usedInputs g0 := by
        rcases h with ⟨g0, hg0, hu0⟩
        rcases List.mem_cons.1 hg0 with rfl | hr
        · exact absurd hu0 hgu
        · exact ⟨g0, hr, hu0⟩
      obtain ⟨pre, g1, post, hsplit, hpre, hg1⟩ := ih hrest
      refine ⟨g :: pre, g1, post, by simp [hsplit], ?_, hg1⟩
      intro g0 hg0
      rcases List.mem_cons.1 hg0 with rfl | hr
      · exact hgu
      · exact hpre g0 hr

theorem wires_eq_of_unused2 (u1 u2 : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, u1 ∉ usedInputs g ∧ u2 ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length)
    (heq : ∀ k, k ≠ u1 → k ≠ u2 → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ u1 → k ≠ u2 → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, u1 ∉ usedInputs g0 ∧ u2 ∉ usedInputs g0 :=
      fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi.1) (Ne.symm hgi.2)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · intro k hk1 hk2
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk1 hk2
      · rfl
      · rfl

theorem size_ge_add_two_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1))
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc0 : ∃ x1 x2 : Fin n → Bool, f (insertBit i false x1) ≠ f (insertBit i false x2))
    (hnc1 : ∃ x1 x2 : Fin n → Bool, f (insertBit i true x1) ≠ f (insertBit i true x2))
    (lb : ℕ)
    (hsub0 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i false x)) t' → lb ≤ t')
    (hsub1 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i true x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 2 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
    by_contra hno
    push Not at hno
    have hout_ne : C.output ≠ i.val := by
      intro heq_out
      rcases hnc0 with ⟨x1, x2, hne⟩
      have hsim0 := foldl_stepGate_inv n (List.ofFn x1) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x1)) [] (initMap n i.val false) (initMap_simInv n i false x1)
      have hsim1 := foldl_stepGate_inv n (List.ofFn x2) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x2)) [] (initMap n i.val false) (initMap_simInv n i false x2)
      have hmi : (initMap n i.val false).getD i.val (.inl false) = .inl false := by
        rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
      have hfin := foldl_stepGate_preserves_const n C.gates ([], initMap n i.val false) i.val false (by simp [initMap]; omega) hmi
      have h1 : f (insertBit i false x1) = false := by
        rw [← hev (insertBit i false x1)]; unfold Circuit.eval Circuit.wires
        rw [hsim0.2.2.2 C.output, heq_out, hfin]; rfl
      have h2 : f (insertBit i false x2) = false := by
        rw [← hev (insertBit i false x2)]; unfold Circuit.eval Circuit.wires
        rw [hsim1.2.2.2 C.output, heq_out, hfin]; rfl
      exact hne (h1.trans h2.symm)
    rcases hdep with ⟨x0, hne⟩
    have h01 := wires_eq_of_unused i.val C.gates hno
      (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
      (by simp) (by simp; omega) (by
        intro k hk
        by_cases hkn : k < n + 1
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
          simp only [List.getElem_ofFn, insertBit, hk, dite_false]
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
    have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
      h01 C.output hout_ne
    rw [hev, hev] at hsame_ev
    exact hne hsame_ev
  obtain ⟨pre, g1, post, hsplit, hpre_un, hg1_u⟩ := list_split_first_used i.val C.gates hused
  let c : Bool := match g1.op with | .or => true | _ => false
  have hc_cond : (g1.op = .and → c = false) ∧ (g1.op = .or → c = true) := by
    cases hop : g1.op <;> simp [c, hop]
  have hnc_c : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2) := by
    cases c with
    | false => exact hnc0
    | true => exact hnc1
  have hsub_c : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t' := by
    cases c with
    | false => exact hsub0
    | true => exact hsub1
  set acc0 := pre.foldl (stepGate n) ([], initMap n i.val c) with hacc0_def
  set acc1 := stepGate n acc0 g1 with hacc1_def
  set res := post.foldl (stepGate n) acc1 with hres_def
  have hres_eq : C.gates.foldl (stepGate n) ([], initMap n i.val c) = res := by
    rw [hsplit, List.foldl_append, List.foldl_cons]
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_eq] using h
  have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
    rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
  have hacc0_len : acc0.2.length = n + 1 + pre.length := by
    rw [hacc0_def, foldl_stepGate_map_len]; simp [initMap]
  have hacc0_i : acc0.2.getD i.val (.inl false) = .inl c :=
    foldl_stepGate_preserves_const n pre ([], initMap n i.val c) i.val c (by simp [initMap]; omega) hmi
  have hg1_v : ValidGateOp g1 := hgs g1 (by rw [hsplit]; simp)
  have hpost_v : ∀ g ∈ post, ValidGateOp g := fun g hg => hgs g (by rw [hsplit]; simp [hg])
  obtain ⟨b1, hacc1_g, hacc1_m⟩ := stepGate_const_out n acc0.1 acc0.2 g1 hg1_v i.val hg1_u c hacc0_i hc_cond
  have hacc1_len : acc1.2.length = n + 1 + pre.length + 1 := by
    rw [hacc1_def, hacc1_m, List.length_append, List.length_singleton, hacc0_len]
  have hacc1_i : acc1.2.getD i.val (.inl false) = .inl c := by
    rw [hacc1_def, hacc1_m, getD_of_lt_append _ _ _ i.val (by omega), hacc0_i]
  set w1 : ℕ := n + 1 + pre.length
  have hacc1_w1 : acc1.2.getD w1 (.inl false) = .inl b1 := by
    rw [hacc1_def, hacc1_m, list_getD_append_right]
    simp [hacc0_len, w1]
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc_c with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hout_ne_i : C.output ≠ i.val := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 i.val c (by omega) hacc1_i
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hout_ne_w1 : C.output ≠ w1 := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 w1 b1 (by omega) hacc1_w1
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hpost_used : ∃ g2 ∈ post, i.val ∈ usedInputs g2 ∨ w1 ∈ usedInputs g2 := by
      by_contra hno
      push Not at hno
      rcases hdep with ⟨x0, hne⟩
      let w0_init := List.ofFn (insertBit i false x0)
      let w1_init := List.ofFn (insertBit i true x0)
      have hpre_eq := wires_eq_of_unused i.val pre hpre_un w0_init w1_init
        (by simp [w0_init, w1_init]) (by simp [w0_init]; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp [w0_init]; omega), List.getD_eq_getElem _ _ (by simp [w1_init]; omega)]
            simp only [w0_init, w1_init, List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp [w0_init]; omega), List.getD_eq_default _ _ (by simp [w1_init]; omega)])
      let wf0 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w0_init
      let wf1 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1_init
      have hlen_wf0 : wf0.length = w1 := by
        have := wires_length pre w0_init; simpa [Circuit.wires, wf0, w0_init, w1] using this
      have hlen_wf1 : wf1.length = w1 := by
        have := wires_length pre w1_init; simpa [Circuit.wires, wf1, w1_init, w1] using this
      let wg0 := wf0 ++ [g1.op.eval (g1.inputs.map fun u => wf0.getD u false)]
      let wg1 := wf1 ++ [g1.op.eval (g1.inputs.map fun u => wf1.getD u false)]
      have hwg_eq : ∀ k, k ≠ i.val → k ≠ w1 → wg0.getD k false = wg1.getD k false := by
        intro k hki hkw1
        simp only [wg0, wg1, list_getD_append_right, hlen_wf0, hlen_wf1, hkw1, ite_false]
        split_ifs
        · exact hpre_eq k hki
        · rfl
      have hpost_eq := wires_eq_of_unused2 i.val w1 post hno wg0 wg1 (by simp [wg0, wg1, hlen_wf0, hlen_wf1]) hwg_eq
      have hsame_ev : C.eval w0_init = C.eval w1_init := by
        unfold Circuit.eval Circuit.wires
        rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_append, List.foldl_cons]
        exact hpost_eq C.output hout_ne_i hout_ne_w1
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hacc0_g_le : acc0.1.length ≤ pre.length := by
      have := foldl_stepGate_len_le n pre ([], initMap n i.val c)
      simpa [hacc0_def] using this
    have hacc1_g_le : acc1.1.length ≤ pre.length := by
      rw [hacc1_def, hacc1_g]; exact hacc0_g_le
    have hres_drop : res.1.length + 1 ≤ acc1.1.length + post.length := by
      rcases hpost_used with ⟨g2, hg2, hiu | hw1u⟩
      · exact foldl_stepGate_drops n post hpost_v i.val c acc1.1 acc1.2 (by omega) hacc1_i ⟨g2, hg2, hiu⟩
      · exact foldl_stepGate_drops n post hpost_v w1 b1 acc1.1 acc1.2 (by omega) hacc1_w1 ⟨g2, hg2, hw1u⟩
    have hlen_C : C.gates.length = pre.length + 1 + post.length := by
      rw [hsplit]; simp; omega
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub_c res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega


def F_3 : List (List Nat) := enc2 4 4 (rowFun 4 f_3) (List.range 16)

def c_Kw_3 : List Nat := [
0x10000000000000000000000000000000000000000000000000000000000001270170005d8002f95f0bdc8190200000000000000000000000000000000049a054001ca000000ba8005ecbd4002f4042000e4800000bcc002f25e2000099742020000000039000000000000bc0480005de000000000000000000019e5cce3800000000002ee5da0000008f2e471800000000001760005d60003924c5d40000000000092c000000007140b000200000002e95d09297380006c710b88005cc000000005ca0000003149292000000000b9123ae348c000100ce1fe9147f13611c2344608b0009100000000070ce11c138000000000000000000000000000000000000000000000000000000001fc000fd37e6f8b80000000000000000000000000000000000355c490c0016f5c2908002e00ae000b70002da5b0000000940009a80026800000000000000b5800482b7c000000000007e0002d4b78000fb266b74001bd000000000004800000000047e000002dc000000000000008f838adb2d26f16d2d95b00005d0002d0000000005aeb58001670006ed6a800000b50dd0000808f4000a30ac1542a066000b4c002d25a2b4167800000000000000000000000000000000000000000000b92ccb38b2a3c000000000000000000000059a228dc9b85986dc0023b112b2c669644740003f1320ca00000000000000db239000000000002628e000237000000002360000011a800000001650005926d4000000000005c0b71f400000000368b20002c73660000023458c8cd628001f2001191b22608c5181b1000b1161ac2582000000000000000000000000000000000b0097a2f00000000000000000002bf0000000022e16c2880000014200000000000280002be0000000022d57a00000000458000000005788ac000000002d4b1abb0000015d000360000002b9000000d780035c6b4d622a0006ac001aa452ae15b8000000000000000000000000000000000000000000000000000000000000000000000000015b0002c40900001f0000000000000000000000000000000000000000000056a000d48280002d0000000004b8001610003301389f07e0000012d0000000022806089c1480044c000000000005800012c2564a8598000000000000000000029a2544800000000000000000000004a5118f80000000000056800000222566ac81f000000884000000004a0002200340001e8f71ec0000000000087c291a805e0000000034e0000000043c0d10e82e00000000000438000001a607249c7a9a524c3d0928f3000ac55807055e6910da1a432000000000000000000000000000000000000000000000000000043000000064000ab83786300000000000000000000000000010b80055a2790b0cb00012400215000850591a31101200000055800026a1308eaac002aa0008480000034457caf000000001088003420015489d248aa000210000680000002ba0010780054e0007920e54c83552aa4000570001231623c4ad9222b40000000010e67c000000fa000002a30002c0cf2a2000000780002428307786e1dc3b4650c9000a84002a0416829048000000000000000000000000000000000000000000029f33a6703e06d000000000000000000000053c0010415953a5600029c00066c640462ae0000020710c818cd19900000000205408a6c00000000001018ec138a68000000000009000023e0000029900080800000000a60000851085588f00052ea580000015e0000000052a000002010c4000001982aa550cb953000a51001ff2a40000000000000000000000000000003fc544638eb00000000000000000000c632c0cc001fd136184fe0002a0001498ea000000ca800524000a79fb29c47400000000000748000007e800291000534a611c1d0001481f9296a3c000000000004d00051c650c991b3f008c0d81c0120340780e0140180400b,
0x10007d80000000000000000000000000000000000000000000000000000000000000000000000000039800000000000000000000000036a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f500000000000000001b48006d00000000000000000000000000000003244680000000000000000000d9db30000000000000000000000000000000a50000000000000000000145b65322000003643e80014536300000000099512a20c806050e000000ae15a2604186c0d6001b11491ca39071919000001431f331e5200000050a7c8c736108a7c400000000000000000000002fb606bed794235d6b8d6cf80006b4000000c5000d6400000000a0dac357000d59aa8006a800000000000000000000007bc710c4186308608c01c23806f8de28ed4d411ee000000003526a251800000000000000003da634c618b3141ec8c117312a04a29ec158510c40000000000000030ea013fa7e6a09f53e11630c131a798569c060f59150000008a02b3d4d35a6143006d2da5349000001a434768cd1400000688064028070000008981200805000000002d0c0034200000000000000000000000000000000000000000000682000000000000000000000000000000000d00000000000000000067e000000000000019f0000000000000067a00000000000cf0000000000000033b00000000000000ce8000000000019cb380000000033766ccd400000000cd1998000000019927b662cc197b2e22400000000000000001e93d0000000000000000000000000000000000000000000000000027a000000150000000004105100000000000000000000000009e40000012e0000000007817888800000140000000001e8130003080000001d09611000000220000000dd000000001e74f00013b80000043c5f9e6000000002760000013a98317c000000003ca00000079070cb4000001560000004f0000000002d06e000a10000001741110e000000001e40000001d82521a000000000d4cb00001e0b878c000003c4000000006563713a00000000000000000000000000000000000000000000000000000001e16540004b0000000003482c000000000000000000000000078194800282001943270b610cc10000002a8001df000254272734e40000005a0841a000271280000001de000c98001dd302601928000002a45e9dc000000bf8000000009f8db0000000032400000191b221b4c84002701b29bc0010c6403600007815076c0000000035c2c9da0007658fa6e0000006b06763c0013690b020c74ec0943aec70bf0773ac000000004d8c6d35800000000000000000000000000000000000000000000000000000026a000000851d54d2000ea0760000000000000000000000000c680000012674ce900027c105340000002f18c97d4ce354408001a80018c03a2125f0bd80062e00000316000998001d162a0018a0004ca4203a80000000000000000001320bb4c600000000626000003124c40000000027a000000d3000740000920b0001888000005e883a6100000000310000980e787461e000000000225e48330e0000000007361a0000000020a0009e00000000000000000000000000000000000000000000000000000001784be9792eb0c0000009d8a7000000000000000000000000073985800614000000000000c92e309000c218380060c2984025b274c14000a54b40000030439a00000000000001818a400000069000000c08bbb0100000000000000001801395fe00000259000000002fe000000002fd1a2960002fc00095d7d8912089592a8000009512980000000129000000001288d0000000000000180089c0005f40009b9cc000940e580049e0000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146800000000000000000000036b00000000000000000000000000000000000000000000000001461f71ce00000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 11 c_Kw_3

def c_P_3 : List Nat := [
0x121a9eda7a0e03602405a0d4f882d3dc1332684c08800e3c8418710b44e0280193b01202e181fe8266480381300a4129a2c04260440071e61ccb0849fe01400c9d8090170c0a8c1323401c098052094d1602130220038f30e65841cc680d2167fc849fe20e5461893b00402802b0665a1bd90a1393236e469de0d80143587621a61a3d9360126369422d2ec030baa70712582609102e6969c295f97a43cb8a122de7c5be92796a2a8bc9ee4f27093b9c14ea701399bfb3ab05ca9aa99a445c322797c60dbf22196c791bd21e964505bc21d96078c388981481780381321e00e9a2c0426044379842f6b91591f7f76c71d6b3075ecc5d9b33776cdde432b760cc9dc336778ce0001af6efc790893600a1b4ef06b0ed230d147b1da1bcc20006ee1c1c41754e001436b250d61da4415d8f63b037984000ddc383842e69680286d1ae1ac3b4802431ec6486f308001bb8706f85c5090050da35c358769005663d8c80de610003770e0df0b79f10449f4f727b1c29fd73f87284000382724e89d93c1793dc034859932126488391a8244dc869860080280498d0064d98706d00e04c87803a2e6b4001afe3c8463d97726c01435a700da35e45a129004898fa5a62895e1114f8325308600d20e634849f1216a10388986fa49e5a8aa70c89e5f183148179059aea32ae1069afa36ae507a2aa3eaec37984776cdd591f7f76c71d83320006bc872112ee024c680d21a53c8398d2127c485a848469680400a0064da8b9ad42006d07ac341ab0905ac100a4129a2c065a1bd8f21262c8358919e6206758706d2ec030bcaf14260448780300e04f8fae84f21553b8544ea14d398652ea3b4b98ec2e2324b78c89329ce452709049be3f1d88f89b2bf17d8f41d8350050daca8bdae40de610003770e0de5bdb7f70ee52ceac101a42cfc90731a424f8c1b4b00200500326c4353fd1735801c0990f0060038f30f62e0110520c41eb0c0690929441cc6c174aa0200500326c4353f10b4f945cd580702643c01800e3cc3d89804414835612518282640400a20c0340193621a9f485a7b2126168ba2900e04c87803001c7987b1100882d6081b422b0d07ac241ab0505ac000084a9a2c00449f4f727b1c29cc32a750a69dc2a2790aa9fd73f872840003857f2f2bc4f727c0445e00627b2265dc157872849fd7397b5c80003816e2e05c8ba2724e89d93c71f5d07dd58b5f55ed7956b5d556a0d54b5c54ed6cd736056acbfddb1cf0e508002b23eed1bc39420009fd73b45f0e5080017b5c8d13c39420001bcc2008352494d388234a1acd186a95c1a4520091420704f82cb8471edcae85587dd55ae7552b9153af455e7a8d5914562d34d6817e3c00959b4e35e613a9142362cb9d5a7a146cb5ddb37760cc95ab2f001e1ca100834e3ccd286b3461aa570691480245087813e0b0d4a82b7492adcae735e610d68173564538f002ea450953af4552b90d8b2e7569e851b2d766ccdd8332f76c7000787556b9c041a524868c354ae0d22900489f0f22842e1a96ae69daadc55e36d9721af3086b40b9ab229c7801752284a9d7a1b165cead3d0a365aef19c3af663eed8e000f0eaa57206995e3c8520093440204f83b1420e8d4b5634ed50d2b53b8ebd2da24535e610d68173564538f002ea4509d5a7a146cb4d8b2e77cce5d6b30f76c700078754ebd1a0e28656001e432b6818a195800784ce99fe28656001df33967d8a195800778ce19ee28656001ddb376798a195800770cd99de28656001dbb356758a19580076acd19ce28656001d9b3366f8a195800760cc99a628656001d7b316658a19580075acc13d628656001d5a7a695eed8e00056acbda4fbb638000d8b2e691eed8e000146cb5a17bb6380031432b65d88996b0e00389597806000d08bc627661c780103a224dd98e6294f5d48a106e686ea995f86696289a3e1b66387599e1f66b8859b62b670003ddb1c,
0x15c4aad232ad5c66c5973ab4f4001a1376b6aab852a6c3dc9e461a771849d460a73181e1ca10000e05e52780c2f282cbb86d2ea3b4b98ec2e2324b78c82f6b900034261d1ed2723c4f62893c8554ee1513a853000c39a157f4780893ea3c4e61953fae7000d093a27a4ec9e2bfa3c52e5080744d2785054293f3e44f4c713b28e000a23156928f9212444800f51481a48eb4922ad1486b4120acf47eb380024865b5a0ff8b4a38bed0822783252f8f80000e0040030e62a014859fe01a434a610918c42c6290706506081c2a14d0981880021cc5591b27006769272b015ad84d49ac0106bcd51ab1586a44b9a7104694359a30d533488dd049e6c5973c8656ac8fb80054caa1552ac55ce545298d3876d8b837b3b4ac056b4634edf4e21ac0116e5149ab1586a44b9a7104694359a30d46bc4c4b22822900489f3d1744e53953c326037b2c208abc9ab0f1dc1ac3b47b2140242faa7114aa445aab118ab4468a103b6c80ff1f054ac8fb9b165cebd988a365af2195bab4f4001bb9770e24ec0690d52642cffc31276008051093fc41cc680520801c0990f0074d1602130220038f00861ccb0821ab35e2615388a55222d5588c55a234005b30e2abadc8a54520348694c212318858c520e0ca0c10385429a1303100402993063644274029da924ca64732872a93dc7a4d716931c31737045c9c0171ba293ae5975b8e726e1100b7c71ade1c55602b5b09a96b6585ab9a86a4899a7224698888d60083562b0d489734e208d286b3461a8d789899a44663a799869e25f1839749da5c2751480258a0b013e0b24026eb720555388a55222d5588c55a2345081d00e04c87803e3e0a80485f5647dcd8b2e790cade133a77cce5ddb3776ecd5dab34146cb5d83327569e8005b32ee1c4352ae6f6df0ed00d21a53c838e82167e88494a8469660e93883e5da0ba5263e1318c99f636681898869169ca4297e90e5fe3f9da0e0014368db9301bd9610421e00e9a2c042604437984001c79bdb81706e1dca1770d4014ed1ee4f27093b9c14ea701399bf2f0032ceac12ea9c0b9a5a2e2848b79f10e26b4bdae4000d0dbe3776f2dedbfb81706e11c3b887285d8d680c2ea3c0b7a0e2e6270b887c2f24824026e90a5fa4397f8fe76a3d90a2f6b90003436f8dddbdb817065d8389ad2e0ac056b4634e6b0041ab1586a44b9a7104694359a30d52c8a08a401227cf45b7387744e537b3b4e54f0870359210cfc802451f84347b0db26037aa7114aa445aab118ab4468a103aabc9adb203e6c5973af66228d96bc8656ac8fbbab4f400196b0e626c558c9ae6ee5dcd6008346accd48f634e3d4d582e34a698d68389722f65a036966436579e213c024529abb7823adc1c4b6c0d5a123c700369be0d76f4162bf1d74f8088360054f62fd5388a55222d5588c55a2345081db6407d398dd4ea3793b8df4f23823f0860d61d8d8b2e76acd1d833275ecc5d5a7a146cb5591f74feb9c37984f0e5080031335cddd571778f5206428703583fd580ad69287cd60083562b0d489734e208d286b3461aa5a8aa362cb9d83320006b9532a8554ab1575b914a6acd5a1135a0010951732603486a8d21664c849920004188741332406d079ac41a6ad05a2900084908517356014358760da36e3d86d9301bd879376584100200a0069f28b9ac41c06d06a6c41612c04a5183039e0991a00e04e9a2c042604437984000ddc383796f6df1c53942efc79081074a2014358760da36e3d86d9301bd879cb6584ee0991a86054437984000ddc383942ef4d4838034f8b08029376246798706d8fc7623d0760d4014368d79004898a26ca38aea8b9ab00e04c37984000ddc3837b6f85df8f4128320210520d4d802801afa00a958000068320228eb144d801435a6c0dac9e3e99d91cab188a51644c2a0a09984e0c8379840001c1bcb8a2ee41c04a5103683d3fa0d4fc82d3ea130220038f210,
0x170ce3d8827b33a030ba8462e6830b886e2de18a45841906366490950d8014bb8bf2f2384358682f6b9037984f0e5080037e70ce3d3dd960e0a10048a104227c284b20a331c11b4620cd6c84c4a15d17c3d8a365aebd98bc2674002b11ad1484f41ca7f01a41c2590930a43c0190b296434a6000e3c0220ca0b29806d05a2e41a285088b441e58a9713aa502968e09000402804a2a00a6b98f87d64c2e19008862eb2588a3348c06922864ab60e5a982f97e10ee10126285a1c3041b0842e450469023c0ba00c2e6271899672e21f2438bcb0635a3f858706339bd835b7e796db90d97414a59051ac4426ae0bb69c1d1a31062de395208ab8be1ee2c8458a426e250ae278038a0a7f2867b11f8f8276186a69ce8921cdbe015b700b1aa026980095ad02398c140a2804492063a98174fa9f40381321e00d09811e3e44d219b4776cdd591f72f6b91dbb3575ecc5e133a778ce1d833200027cbc06d35a0e53d97627d5481e3444a00348491b21aa3c859f820ea3a0c8d082c9500010e624c5404a2a03683d1520b35c834d7a1114147d7ed194a146d29d2714800109312620c598f00535cda8ba00c48c068b9a8b2e27d8b78e648a1e920916492060bdae40005e3a90394f89ecbb03c4848f8a0a7f03491cf6245318904c5249030003a903c4848f8a19ec3d89180d14201c90cda13f40354d88c4f4c28fc7c34b5084ec30d4d39d12439b454fe4f4572413640f46994110a9143244b20d53cbcc5721156c1cb474fad4d3e1450089240c75302e0004f86d35a0e53ea7d0e2df990dbb6596191f4b6564ac8fbbb36660004f86d35a9f5a5a84060de06adb5219600b34b0066ac8fbbad6600004f86d35a9f5a2a7f01c4fcac13b2ae000a214027850a2da7e06ade86b5b721b6085ccb20a2ac8fbbaf6620004fa7d0da6b5a3a7d024e182cdc308763824cbe05eac8fbbbb66e0004fa7d0da6b5a9a7c06ade82c5b721b1f8434b205cac8fbbaf6620004f9770da6ad89a6e01c4f42293f2b04ecab94110b1604045a08115cbd83600e0e41cb5305ed5813b5404c6b0041ab0512fc21dc2024e1820c8a0995683e9a71ea6a47b1a5259300129a325b3082e9af0bc294554b406c0ec0314500850cf6753005c7c151b165ceed9bab23efeed8e3b0664ef99cbbc6700004f9770da0f123b1f4d85e5a38b907001d3e02206e6493b96eb245013994591e120b700c4eab58b887c4f64d13c933b0635a3f858b1e164360050d69641d806ea600b8f80000e005c5014b8c0ecbca4f0e203e3da4ea9c6cdbd8354feb9fc39422f6b90379845647dddf339000c3923b1f13ee19bb342078c4edb1762e85c8c900c2de120b884791c10a4604d710082e2079714052e303b2f6b91591f777cce5de33800027cbc1762e85c835a5932e508074460205054293f3e44f4c713b28e51402753005c7c000070020018723e4809092234207a8382cb8702563824dc3086d48bdcbe0515683eb1e29e010050033b4c647bb1105ac501e1aa0106b40cb490af15842c4d10850007326170c884493f2b04ecabd623a75789ec5a080d683f3560696584ad92280e380b38a02868c969a52586a47b1a71eb2e45ecb121972840dc60773082ecc004b2d01b09e0126bc2f0a54d850d4b13d15d12d303471729f01127b2cf60c6b2af5cadec1a945009d4c8903b2f002405c1323443c01f1f00001c00c8f09124c3127328a1c407c7b49d6f0473801b5211070a10756d0183780cd1f077ab23eeeed9b9b165ced59a3ad660f099d3be672ef19c3b066428d96fbb6389fd73f872840001bb426ecc3836b132de9e13b274a9e91edb19232441c8d00021d04c8d11541806c8400d41e8ad059ae20e2648694f4222800480ba42bfe8ca5082a33e11a59a4e290859fe826be4878034260478f80000e0040030e62ac418c31e00a53c041ad24c6bcd29a31e46ac561a912e69c411a50d72b834aa9,
0x154e4055490255a5d04f83b556935591f777cce400356b3b5fa4cdcb64571835a4601069c799a30d469435cae0d2290e59af5066b5ac9ab6b06a5412a7202aa48109f0766c5973ab4f5eed8e3be672002e5b22b8caad26808356690d79a53461a8d489734e208d286b95c1a4521cb35a6f9539015524095697413e0ecd8b2e7569e9df339000d5ae5b22b8cdd9cab0e5549180286b0b41b4a006f3080003859291ce2d1d93b6ec03c001778f41c49d8083562ccd4a2534e880d29a634686e6109697e12a5b83796608658824140024d785e362cb9df339776cddd9b3375ecc5d6b30146cb7ddb1c5647dc00322b8c278d60a43960245089614a6366182755e7bd5390155240851b2d77cce7ddb1c000d59565cb72b7195509e35a6f80d2412888fcf593e01c504dea452ca90d66d6335e4ec8c93d32251402249031d4c01000e3cd0885a11698509231af0349048b23f3109240c000ea4919212442826f43d2440340f40824322f11caa14001c4fcd7a412c88fd1d9450089240c7530044f4c893b2320038f342216845a614248d58cd7b6806c01d2201a0722e81e810486d9e2811f88e54c1d806492063a980247e8ed20964001c79a110b422d30a1246ac64fcd7a7d0d80143582b4f80883894892618d3c8e04ee37d3a8de4e6374bb1f04f66bd9183162ebf00100a00a6b23da4e70e04987937b8610c04a5e97c0be158ea84e0ca0da906a40e5a190520c036ad064a964bc869f421646484949488069238b835607887803492063a9802e3e001579ef88e5492096471c05ae50816f20c2da90c9600cda2073890185c088eb7a2f65c1286982ea2811e0de6113fae7f0e509591f7776cdddab3475acc1e133af76c700014200c6b4d74c72768f81cd6313e909931ac0185ccae17554a5c55216f5472146d4826441b002b7e5085dc5f87135e9d57006b0d09e4df27737b61d6dd9348565c7e1791c25ed7206f309e1ca100071ee01933868f4c599127b35e030b7aa92ee4ecb88e22ea390b98e39149c5bb00f2f6b90003868f45e13b2784e81c4d780c2ee6b0b88e22ea390b98e36ec03cb79180e001539ad50da3553aad30d61a13c9be4ee6f6c1167b006eacb8fc2f23853d1cb62494e8d1af41806d07abf422a298a2566304e297b0b62033d098118282660c0e78383a10584b65841004a5e8563a88300d212524869f4216464878032f6b9037984f0e50800142e3cab8d713b71ede1931aa48c9158747a00a6b00286d0cc1ac15c7c15e1c4a44930c65d8f806f308000a171e55ce3dbc32635491988a7a3960389d91d2826709f99b89a4f22fa690005109e35b284d241e9933ce27804ccd4502842db613ab2b81c464540d090732c208c3c9b80950c0f0f624531890cc5a413148fcc4f53005c7c003c865628d96bab4f4000031ad14850cac00a00672c0293782646887803a2e64d09811e3e00000006010c3c9b80a00672c0293761c65c04a86284038a095427e54c9e99627654a2301007801c1b9576860fc1ca7d4f8089ad0236ac09da40194ee5b8d6008b24500d581e714050d192d34a4b0d48f634e3d663050b8c0ee6105d9800965a03613c024d785e14a6345083a5569193c933b680c13a96f72836ec7859afe24dbc066b2c2543600555ebe15490254e4043582bb949360991a21e00e8b9934260441d80628a013a9802e3e00003a5d8f83be4784892618a4c2184e6515569c7b865cd3fae7362cb9591f7784ce9df339778ce1d8332146cb7ddb1c75acc037984f0e508003264f41c0b7b866ece3cab80e282210a1a9e27a1ec9f95827655e260578bc1d62d04028a013a9802e3e00003a5d000c99a4b576b60dcab80c2f282cba8ed2e63b0b88c92de320bb9488f403cbdae4000d09bb27a0e282c0617733a5c464c7c4da5d4721731c65bc8c47a01e1c1422733729e4df27737b6056a5971f85e47097b5c9e1ca100064cdd9bc37e,
0x15cd71c0a5bf2e56e40ab8b3bee0cbfb7d1b12390b486421200adb563a2d383a34845d1694e4521360f4c7ab11fcabc7edb319addc8547a2401c0f72771849d460a791869cc601b165cead3d0a365beed8e2b23eeec1997872840001d1796860e58793d2e8020d68383563d25785b140024d49f434e6f8d29a6346408d785e14a54d56af713e79954aec54eba955a4ab9605ae088fb7e5cade971b7692dc79e070a4fdc197f7025f9bfb2392485e4421190c8424220f904a99ad2686a0995a70746982e9a52618bc66e2a2038a43ae2811f89c805588fe55e3f6d98cd6ee42a3d1200e07b93b8c24ea3053c8c34e6300d8b2e7569e851b2df76c71591f7770cdbc39420005e5a183961e4fcbf00835a0e0d58f495e16c500093527d0d39be34a698d190235e1785295355abc955aeb13e0b154a4954e916e2820b7a5c6dc815b6a921c49817025f9be8d86f2c7a4621490883e4015b8f8a89aa17c6982e9a41cf6881ce2c1568a047a2611d890185588fe55e3f6d98cd6ee42a3d1200e07b93b8c24ea3053c8c34e6300d8b2e7569e851b2df76c71591f7760ccbc39420005e5a183961e4ecaa00835225cd58ac35a2b4d186a34e208d286b35e260d8b2e0001c5582ae54caa1552ac14a54c071412a84fca993d32c4eca900028850a2395207ed0905a7c0441c0f72791869dc612751829cc601780185dc379753465cd0d1714325bd0c49937f5fd2337703f6cc0ea7f5cfe1ca117b5c8ac8fbbab4f4003a930e65ac9850dcb4f4c89c5b7d70a6b1ab1c00185d4231710f85dc4e97319522c20c7f0b12391d86c00a5bcab97955e1c50586b0b4d8521b4307f64c1a27c0449e4e12773829d4e027337f6750db7703f6cc0eb7b06b6dc2e38702570c0e38e02c5ed7206f3089fd73ab23eeeed9bbaf662ead3d000ea4c39930a1b969e99138b358d5abf49937e01c1c9d106e1ca2d20788e550a02252867b09ea2e69256c1e98f6a2844bc00c9124fcbb9482ea390b98e32e2388b7918902360380050d616ac98344f8088368936848f13c8554ee1513a8534e61941d8062f6b90379844feb9c0075261cdd93d38b6fae15ab57f48c7b12198b47e6240075207850cf600707273c1b872898556239960000e9a183c6904f51700e27e54c9d95288c1c81b0070728941d80628a01000752686d401e3482805089e22501c4fd0193b23b15532c4d39e000a2350690500a113c0728953da1130c0038f00821a618c321003643006a0b45c41c7552e2750a85310f00684c08a0d14283c5ad2814a4243010b1350903f800e3c02001b2164e881b0a7d07e5e0061770dad09271751da5cc761711925bc6447a01e1c10db7703f6cc0e97b5c8ac8fbbab4f4002e5b8b359d4850b0e644d5a4cd9dafc86c0617508c5c43e48b0831fc2c1731945bc2406c00b2391d86b0b564c1a27c0885dc8097949edec1adb70b8e1c095c3038ac4e4dc64985ed7206f308ac8fbbbb66eebd98800b96e2cd6752142c89ab499b3b5f83821b0122842509f06d2f912cb51ec28d96bbb66eec1990001486a4fa0091420dc4f83696c8825a8f5146cb5d9b33760cc8000a434e6f80489f04a28410cc12592c8d30a365aef19c3af662000521a534c0244f85d1420926192d96086c51b2d77cce5d6b30000290d19020106ad5b9af56a68c351a912e69c411a50d733488cc74f2290e59ad37ce506d86c00a1ad232ab49a27c1daad2e971c0a38b47764c1a27c0449ec5fb2c55d23c4ea791c09dc6fa751bc9cc6eaa7202aa48138e02c6c5973c8656f099d06f308ef99cab23ee9fd73f87284001ab322b97266ced7e0e05dc8081b41a4b907b63a5c9710584b00802804b0c0060c508b64860546158ea84e0c88300d484068869f42164648494948eb300381321e00d09811492063a980248a6e00071e2844ed1f55e480c9d96b232a2635578fd14872d8724635a6fad98cd7289cdbb97d,
0x10e0dedc41772123f49b80702602543b0e349c7c8a4ae0d2ead3d00014a6ac668fd55c2b1871a4354020d692d35e696d98cd3463c8d292434e3ccd492595c1a4d8b2e5647ddd5a7a000295bb0ac1fcac056b4224d2b834bab4f400052db235a4b4a987000a290412af26aac5222ad11aaac462a9116a9c4506d3ae1acbedb203e5e43547b49c1bcc22b23ee001a157e61cddc9604a1400265f02814a2b1ddb37146cb40031f13cab8d58f611ce009f5bd17a1b002cb81ee1ac4a1aa0106bc2f1a325ae20101ad04c694960a51546a47b1a71eb3082edc40f330012cb406cac8fbbb56681bcc21b165deed8e3b0664ef99cbbc670002c4b54b20c643809f1ea01c1c90806e15e2b08589a2100003a078d25a91412b62ac9e00e48006921a3427e47d1f8f82761852387d48a192aaa638a22eaa69ce8921cead83907001c1b92028a01124818ea64480003a2840f1abb5b63ed49a234c280448d04873b65d92c86a00a1b45406f308000bc07013e5d0b931b70562caa07b2789fa2f0758b410000144284501abb5b06e4800286b14e1b44bc812b4df00adb80581bcc22b23eeec19900061c6ac3809f2e625d0703c3d8914c6243316904c523f313d4c8903b2f0001a130e286384038390e80dc204521d716d3f13e01c514027532240001d35769c500a103c2744f0618050da104358a791411a408f00de610000706fae18ba8c216a8380dd2860e8348aa0b30b0943010801a41c60a13022434c300901704c8d10f007c7c0000700200187321646c9c0290a4203040da0d25c83d5f52e4b94a984a0b0970ac7542706484c0880901704c8d10f007c7c000070020018732364e0150810718212c8300d41406c8494d41e8b106abc83e5da91b014260448698601202e0991a21e00f8f80000e0040030e00a4290831a1800348494d20e3a20f97683a4e18da236323de5d9e59722f6df0ceb78239c10bc70036a4309c908570869862167f80200a006769910b39841759301e98c1400480b82646887803e3e000038016280f25a03676ecd5dab345647ddd8332784ce9df339000c38d589f0da5cc4b80c2ea688b995d2e2484b795991a6064493f902361c402070823dbe0152ee4eee2079b8079adc02c0e00144f0090da75c3597d142075bb0cd2f6b91591f7778ce1dc336760cc837984146cb5d5a7a0005e23d57e1496cc4100e282a7c9fa0a27a8249da088ca9a81b0070729adb0ab0932786b41ff728729962b6ba07a2661e73540204f0093527d0d39be34a698d190235e1785295355e4d58786a35a1ad58a441420755688d5562315488b54e22ad901f2867b1bb20b07a63c381ee4f63853c8c34ee3093a8c14e6300a2804492063a99120765e1591f7790cacd8b2e146cb7ddb1c7569ebc3942000d08bc86a1b1200adb7c02ad200cdb80592d01b09e012294568703dc9dc612751829e461a73180ac8fbbb066428d96f87284000bc8a05606b43593700e04c04a87e3e7a8d500855c54cd48973461a8d388234a1acd78981484815388a55222d5588c55a234d8b2e0001c6d9ab061e6b0350f495e788d500813c024d49f434e6f8d29a6346408d785e142075d5a7a362cb851b2df76c71591f70016cd879ac148480041ad0706ac7a4af0b6280049a93e869cdf1a534c68c811af0bc294a9aab5ecaa57a89f0f2a9d782ad38f72c0b5c7029714105c32e6e3cf038b3bee24c0b874e52490bc8e42d2310a48a556d69343563a2d50be352211178ce45a40f160cd45610a5000713d2e84fcbf13b2a8abc7eb0e3629180d24525e90d1824145e8fcd854a20a0e0038370e4ac47f5b319addc8547a2400ec0324903111ca91433d80f4c78703dc9dc612751829e461a73180514021b165cead3d0a365beed8e2b23eeef19c787284003a9179686428041ad0706ac7a4af0b6280049a93e869cdf1a534c68c811af0bc294a9aad2e8aad7689f058aa524aa7,
0x175acc1d5a7a000c3a604bc2ee1b40713b0c24fc7593d15d12439c530e912c83000288d19a73442845001c8cd4fc4f45745a12512c831412b60e003b56068d20380373a16491db8a02961085d5f113564dac8f13b718e5c81160918d7b23062c5481a1044f09c62c192960ec0335309363c2cb4717360c6b34d3796249f38111d6f53a37c1300080500535cc5c78c831b2dfc38dbb0f0c4457c7d0ccde4185b5074c7c2648b082e1c095c3038c4c4347f0b0dec1adb70b884c0880901704c8d10f0060f4084472a450c70945009d4c0171f00001c00b4307f5fc49b7703f6cc0e8a00129f0112731ba9e4702771be9ec5f8712771ec36a751bcac8fb8a50d29fd73f87284ead3d0a365aebd98bbb66eeb5983b3666ed59a00061c278bb86d358c71a890b15a06d08a2d41aaf507a2ba52c1692b02a42bf90584b8487ee102918383a10981101202e0991a21e00f8f80000e0040030e63000d9031c20e2b02590601a8280d90b1344243020f16a83450a1113f0903fd2814b49051b20162c70d0c8c153220eed910ad634b5355196d449590d30ce20105c409e0080500535cc5c78c831b2dfc38dbb0f0c4457c7d0ccde4185b5074c7c2648b082e1c095c3038c4c4347f0b01b00286b11a9f0112731ba9e4702771be9ec5fa751bce1047dc01b81c49dc7b0dadec1adb70b82800489f04a84c0880901704c8d10f007c7c00007002ac8fbbaf662294348a365aef19c06f308ee19b27f5cfe1ca13bb66eeb5983b3666001874c09785dcd68aa0106ac1e1ad032c549134947b2046bd8563f2d0275b902a68c3b1af0bc694451a911869c459b165cec1992b23ee000509774fa1b5be0980106b4959ab252d40b531c343630ee48830068c3b1af0bc694451a911869c459b165c0025e3852ee9f43588d3e829434800352230df0a50d2000d388b34c2943480034a228810a50d2000d18760bcac8fbfbb6382943480035e1783903600f11ca90394d650cf63613520f54434224c6b0041af0ed5a0ffb2c20802405a490305140203b00d04c8d30f1fbd4c0110f007c7c569a924a69c799a524868c791ab19b33488cae0d26c5973c8656ead3d00014a1a40286d1b61ac3b4980df1ec369760185cd2d1754e05c50916f3e25e527b892c0e14afb7d24e1c44c4b51552f487cc1220e54c6aaf26aaac462ad11aaa445aa71156c80fb76158cb08200901704c8d10f006c3c7ef1f15a1bcc217b5c8ac8fbbbc670ee19b3b0664000529af0ec030b9a5a2ea9c0b8a122de7c4bca4f712581c295f6fa49c3889835c2b4bb82a96a2aa5e90f982441bb0ac2f6b91de338770cd9d83320002978f8ad35ae1577b862e6df925b802e2de1243822e4de8e1b895e7705775c22016e974dbc38b6d123dbe38d6d8b85c5390df4e2355196d391234a562d18d3b44438d4495b4c444d49132b015ad08935b93566b0044b03c72c8a0cb63c92e13acba4ed2f487cbe307304881ab19a68c791a524869c799a924b2b834977054e54c6aaf3d4aac462ad11aaa445aa71156c80fb76158ac8fb9b165cead3d3bc670eed9bbb866cedd9abb5668ecd99baf662eb59800014bc7cd70ad2f80e003c583340dc3914044b11ca913d45c50cf6355196d4495b4943e0f54434224c6b0041af1fa5140203b00c0209bf5300401c09cb51552f487cc12206ac669a31e4694921a71e66a492cae0d26c5973ab4f4ef19c3b866cec19900014ac3f8f0fd00a1ad3786d1af20d06c80244c5d2c3144af068fcc19296428069091fa41d289760185d5381734b45c50916f3e25e52790d4f6e2d5a3892c0e14afb7e442de90f37843ae54d537d24e1c44c21126d2c0f1cb22832d4554b63c92f487cc122130d3c4cd222dd85610f0061bcc217b5c8f2195bbe672ef19c3b866cecd99bb0664ebd98bad66000052f1e0126bc7e8050da778359d891884e3f99e640c2189a5584a1820b14a0de61000009,
0x1488c8c9e8f303490455a471128fcdb13c4fd5789ec5a080d5813b235c33084b59364d71c0a2490300d80383919ad3c294bb17cd1419cb1048d1c28cb30425140203b00cef99cab23eeebd98bad660edd9a800ea4284a103c35a1ae47a7b2809112138a1e409dab8409842581b007b8e0522da7e072335c584227a394a08e691e1201d80628a011a78529762f9a2833962091a3851966085df3395647ddd7b3175acc1dbb35001d48509782840f13e1ad0d65bc5600706e1001c8cd6ac09da385168a0cda7852358020d59299842598e240b8e0522da7e4f4089c584227a394a08e64e6516478482dc0313b96c4ea5acb98872e211d3cade2ea57ac8094918136c61dc9106001e8100d4016239520e203c368ad2863863da4e2f21a9a18d74fa2b0bb86d70823ee00dc076018a2804ea600b8f80000e006588249660865d8be6ee07ed981d710082e204f1400244f8253461d8d785e34a228d488c34e22cd8b2e77cce5591f74feb9fc39422f6b9037984770cd9de33814a1a451b2d7569e9dbb3575ecc5d6b30000c3a604bc0da110d68385623f8bc90a95e16ed981d7569e8007521429f1a18d70185cc719751c89e42aa770a85c47116f2301c00286b1589d429a730ca1b456d7e07e5e4853421afd4c0171f00001c008a001227c129770da5ed7206f308294348a365aef19c00061d3025e27d158030b98e32ea3913c9bb4eeb64bdae40005d8bc0712dc5c2c28db18c42006c2a14c42c62b2603d09818cc6052c88e5dcb02d71c0a38f056e2c214930c523c2416e0185cc4397108e5d4af48c09b220c010d30ce20105c409ee1047dc01b85dc36979215d4c011071580080500535cc5c1ecb706ec4416cb1048c7c144bf094c4c174b304284c0880901704c8d10f007c7c00007002c844f31d252c647b9aa0106b41c4af0b72e4c10a001227c12bc267429434ab23ee5ed723b566828d96bbc6706c5971a71166a4461a51146bc2f1a30ecead3d3af662eed9bbad660ecd99bb866c001874c0978d0c358ac18c42006c2a14c42c62b2603d0981890715931814b22396008055cb02d71c0a00535ce3c15b8b084c5c1eb1305cc7494b191eec4416b2113cc7c144930c523c241aa0105b8061ad2565cc4397108ed40b51752bd23026d8c3b9220c006a00a1b45687101f1ed271790d484c0890d30c02405c1323443c01f1f00001c00cb10492cc10cb706f2e4c14bf094ddc0fdb303ae20105c409ee1047dc01b82800489f04a5dc36bc267429434ab23ee68c3b1af0bc694451a911869c459b165c5ed7206f308ee19b0a365aef19c3ab4f4eed9bbb5668ecd99baf662eb59800061d3025e27d68435c0616f1de5cc4e1710f85d42347d0cd21c5e47f0b122c20b790616d41d37b06b6dc2e38319d6fc8738702570c0e17b5c8ac8fbbbb66eedd9abaf662eb5980001425d8bc06d15a034849492164648698601202e0991a21e00f8f80000e0040030e2844ec832461540389f88327a1ec9d86c89815e2f07506c01c1c8cd28256da4070b0842dad07e9022c2cb09562a241c7016a3a2d2e502942006e4986398e07907a2c64e29a91b0041a4550598585631a0f14d210034858ad20e2b1a816ab18776449a163a4a59089e354020d68aa07a0400100a6f82622395200a6b8a18e163267d8b8f16222bda2966636681a78fb626219a38b96a61258f84c6860fe428da9063663e866b02356438bcb162a23f858b0635ac7859916106bf8930d80143588d4f80893d8bf0e24ee3d86d4f23813b8df4ea379398dd4260441d80628a013a980221a6180480b82646887803e3e000038016ee07ed981d6f20c2da83a6f60d6db85c6fe1c6dd87870223adea7470633adf90e70e04ae181c70823ee00dc1400244f8255647dde133a3461d8d785e34a228d488c34e22cd8b2e0de6113fae7f0e509dc33614a1a451b2d778ce1ddb3776ecd5dab34766ccdd7b31,
0x13eeef19c0a50d228d96800ea53025e83c4fa5dc368372824088445610a5006b35309363c2cb8702570c0e2b23eeeed9b800288284a127d0da0e46b00835a32cd589e6a8159900b1b202524604d710082e204f1400244f8253461d8d785e34a228d488c34e22cd8b2e5647ddde33814a1a451b2d0013013e9770d63f866b452ccd3c7db471736046ad8b15160c6b3790616d41d37b06b6dc2e38319d6fc872b23eeedd9abaf662eb598000288284a127d072500368d64fc4f422c5a1251605dd5f113574442461fa90c792450c850442c5721156c1c83800e0dc7035637ed683f38a029658345c6396e380b32306372814c2706531c0f10601ac9c9d10922b4bc9720c03682ca620f2c506081d1c120c501e4b409cd4c24db902b63c33b7d185260d1c8a08c5d00616f1be42d13a1113f49051802014014d727b2dac5c1eb1305cc4416b2113cc7c1431c1646a8041ad196d502b17310e5c423d901292302686a00a1b456a130220ec0310d30c02405c1323443c01cb10492cc10cb706f2fc2538702570c0e38804171027cbc0da5e43557f4781c407c7b49cddc0fdb303a2800489f04a0f4084472a450c70945009d4c0171f00001c00a7c1bcac8fb8a50d2f099d3b06645ed721a30ec6bc2f1a51146a4461a71166c59706f308ead3d0a365aef19c3bb66eecd99baf662eb59800061d301a11761c0069208ab47e50c9e0f3492060007522840f1adb570725012224248c3f43613a01d1788493f28958cb22400348fcdb55e12516d3f1450089240c000ea4509adb570725012224248c4f079a7e27a1162d0928b02eeaf9b7aba33000144284d55ab83928090c791bd48a1e923888486330a0120ab8350a2804001d48a103c6aac81adb5706e3806310801b0a853107064c980f42606331814b2239772c0b5c7028e3c15b8b08524c3148f090434c3002014014d731707b2dc1bb1105b2c41231f0512fc2531305c6a8044b304228004a1302202405c1323443c01f1f00001c00bc267429434ab23eeebd988a365a6c5971a71166a4461a51146bc2f1a30eceed9bbad660ecd9980061c278359ac2145bc6f81e64e76a6302964472ee5816b8e0518a03c71e0adc584296813a4986291e122dc8152dc031be8772ea51ac29bb4f0089398dd004028029ae4f65b53b96c4ea5acb98872e211d8b83d6260b98882d6422798f828b202524604d3540203500535a3c8368ad2ee2fd0981101202e0991a21e00f8f80000e006588249660865b83797e129c4020b8813cbc86a0e203e3da4e6ee07ed981d1400244f825784ce8528695647ddd83322f6b93c39424feb9cd187635e178d288a352230d388b362cb8379847569e851b2d778ce1ddb37766ccdd7b3175acc00030e980d093e0de0185d4f696f28a5ed72787284000bc0702ec5c0b92731ba0893d8bf4f23813b8df4ea379398dd4feb9fc39420001c13e17717e06d0899041e7cd06a8941612d2001a20c2a923a3aaba9991f9878b05589d00e27a3cd91242b24169c50f24863e522a3827e20ea8091ab07422605706c01c1c8cd28256da40199681399016d63e4d2dc8154f408ac78676fa3093c9464e67b647215914118ba00c2de2b13b96c4ea5acb98872e211ec8094918134350050da2b5098110760192481801202e0991a21e00dc3812b86071c4020b8813cbc86a0e203e3da4e6ee07ed981d07a04223952286384a2804ea600b8f80000e005a78529762f9a812a9781b5a2833962091a3851966085aa8cb6a60be5f84a1400244f825760cc9591f74feb9fc39422f6b9037984776cdc52869146cb5de33875ecc5d6b3076ecd5d5a7a000c3a603424f86b4bb0f214149c5221018242cff00401400d103261f96583438e02d72814b1416f31c11a46034d6c3aa411568fca1c5f0f69240c75300402405c1323443c01f1f00001c00a431f2ac8fbbc2674001870a10786b435a7b63cc841bd51,
0x10080dc39447196d502b590128d4c24d8f0cf2282335a0fd6583438e02d72814cc703cc9c9d52f25cd581a5920b4e280a5c6396c8c18c270644180690922a8300da0b29906081a0f2c5470483140792d0275b902adf4611740185bc6f9771fc5c42397310f23026b8804171027b8702570c0e10d30c42d13a1113f49051b1c1652f036802014014d731707b2dc1bb1105b2c41231f0512fc2531305c6a8044b304284c0880901704c8d10f0066b41c4af0b61a8028711bc9ec512790aa9dc2a2750a69cc329792141b449d7e07eddc0fdb303a9f06bb421302800489f04bd4c0171f00001c008a50d228d96bbc670ac8fbbab4f41bcc23af6626c5971a71166a4461a51146bc2f1a30eceed9bbad660ecd99bb06645ed723c2674001874c0284501230e325e91079d4a20a4f472243198904b1d5c1c6d581a5920b4e280a5c6396c8c18c270644180690922a434c335a0fd6583438e02d72814cc703cc9c9d52f25c8300da0b29906081a0f2c5470483140792d0275b902adf46135309363c33c8a08c5d00616f1be42d13a1113f49051802014014d731707b2dc1bb1105b2c41231f0512fc2531305d2cc10a1302202405c1323443c01b1c1646a8041ad0712bc2dcbc0da5dc7f17108e5cc43c8c09ae1c095c3038d502b5901281a8028711bc9ec512790aa9dc2a2750a69cc329792141b449d7e07eddc0fdb303ae20105c409e9f06b8a001227c128370e511c65f53005c7c00007002d084c0a50d228d96bbc670ac8fbbab4f41bcc23bb66e5ed721b165c69c459a9118694451af0bc68c3b3af662eb5983b3666f099d3b0664001874c0284501230391e6416a592f07001d2201a07a6391f94307601924818ea600b8f80000e0041b87288e32c0030e6869192024227a390038391760f469c5908b15ccc93c1c64fc702455948fd1c83b00c003a90366aad49adb572845012355c1c63cd218f207001c1e9472740381d80628a0100075206cd55adb572845012323e4884f89e0e300e0e45d83d1a716463c5740a0001d0366aad4aae13f1c0030bb9482e2388b98e32ea390b79182f6b90001784e49d13b2784f41c46f15228665ca2804ea600b8f80000e0040030e88e32c0713b3204f455a400348fd1cd5d22090c7c93f10754048c4c0aed203858421691cdac81160c7451b151214944fd1d1688400da0b0964180690b1344243020f16a83450c240ff4a052b2016323054a454716442b5583a0d5465b502546b0879412040080503600e014d70391acc5c78b1115ec4c4331f098df04c4831b31f43347f0b122c2086c00a1ac7f1761c09f06f03d02111ca907101e50c70c7b49c84c0883b00c51402249031d4c0110d30c02405c1323443c01f1f00001c00b7703f6cc0eb790616d41d37b06b6dc2e37f0e36ec3c38702570c0e388041710278a001227c12cbc0da1bcc22b23eeef19c0a50d228d96bbb66eecd99baf662eb5983ab4f4001874c06842600713d2864ecab23e035165332412c651402249030003a914206e501aa24448c4f92155d220501c501491e276e31cb6460c613832b260d0830aa6ae1009d00e8b69f92388827e31c9e845ab83522c0806a815ac80a991a2c59089e354021c4020b8813c0100a00a6b98b8f1906365bf871b761e1888af8fa199bc830b6a0e98f84c916105c3812b86071898868fe161bd835b6e1710981101202e0991a21e00ca090206c01c1c8d6076018360050d63f83880f8f6939bb81fb660745000913e094bb0e04f83781e81088e548a18e128a0125e06dea600b8f80000e005591f714a1a4d187635e178d288a352230d388b362cb9d5a7a146cb5de3380de611d7b31776cddd6b30766ccc0030e980d08d610f0acd546a5901535744448d162c844f1aa0106b495246034d458a2450f490c8ba4122c8fcc44554089240c388041710278a001227c129a30ec6bc2f1a51146a4461a71166c5972b2,
0x1790cade133a760cc851b2d14a1a5d5a7a000511a183d2846b44980c2e6568b886e2ee234ba8c290029cb78df9240adc208f6f8055c70160d4016e00dcb7013ae50290e237a5e8b296a0f26381e4f62893c8554ee1513a8534e619436893354022bf03f70e049bb81f35a0e13e0d7b86072d981d95e16c5000913e2518e8a362a2429289fa3a2d10801b63ec0d0584b8463a48300d2162688486041e2d5068a18481fe940a564e8810981121a6180480b826468878032f242ba9802e3e000038012861b4bdae45647dc37984770cd9d8332784ce8d187635e178d288a352230d388b362cb9ddb377569e851b2d14a1a40030e6860f401b2111aa689e1938aac59ad023690065a812a358020d588798c1425e2779680d8a2804ea600b8f80000e004d187635e178d288a352230d388b362cb9e133a770cd9d8332000c381e94263c27c4a0d74fa251c7016b940a66381e64e881a5312004029a3310688c3e27a9800a6ba25a95892a51c38126fe1c58b83d6f60d58982e6f20c18882d6ee07ee181cb761e25b837b6e17259821b6a0ea58824b660745000913e21da90d38ae8198f86d6400f8d500835a56109811ea60080480b82646887803e3e0000380198013d591f7784ce9ddb37766ccdd7b3175acc1d5a7a146cb4528693461d8d785e34a228d488c34e22cd8b2e000c39a183d2861b415c930c65d8061734185c43e16f1df20d9047f3b31f58e97508d6191f582173600b348b0ce1a80286d1261c46f27b1449e42aa770a89d429a730cb63824d7e07e5e485753005c7c000070025ed7206f308001873436a6dd9bc37a6fce19a2b47696c99c7a7d128282938a4420304859fe00802801a2064c079910b36280f2630509841765a03601202e0991a21e00f8f80000e0059003e98013de133a77cce5d8332000c38d5b1e13e21c0617108e5dc2648c15322c2096f0905d46117312e1b002c8e4761c46f5930689e42aa770a89ed6d06b0ee9d56c2735aed5d8cd910ad5f81fd850e11694ea7c088d2514b8a028c8859ab1390e201037c02ac501e3870257181dcc20bb7103cdb80592d01b5c30862787b4be050514021792148fcc4a4131490cc5a45319d4c0171f000abc623554cf1614db2007c6a8041ad2b001c00cc009e5ed7206f308ac8fbbbe672ef19c3b0664eed9b9b165c69c459a9118694451af0bc68c3b0a50d3eed8e00061cd0c1e94363e1b46983c3d915d0314213c50471b5309363c33c8a08c5d0063540ac5cc4397108e5bc6f9771fd6404a48c09a1a8028711bc0dc3910b44e8444fd241460080500535c1b449a7b1449e42aa770a89d429a730cac5c1eb1305cc4416b1f050c705957e07e6a80427c1ae6b41c179214d084c4bc0dae2010387024ddc0fdc409f70c0e4bf0952dc1bcb30432c4125b303b2bc2d8a001227c12a130220ec0375300402405c1323443c01f1f00001c00c471965ed7206f30868c3b1af0bc694451a911869c459b165cac8fbbbc670eed9bbb3666ebd98bad660ead3d0a365a2943480061d3002780707a99c1c9088b066a2b0850000e81b3556a45047180e27a6389d94707801c9f8e047e3e1209b2072416ae888a9ab16a7ac7a966c5230e3076018a28046422781b87288e32daa056b20251a9849b1e19e450462e8030b78df21689d0889fa4828c0100a00a6b98b83d96e0dd8882d9620918f82897e1298982e9660850981101202e0991a21e00d8e0b2354020d683895e16e5e06d2ee3f8b88472e621e4604d710082e204f70e04ae181c0d4014388de4f62893c8554ee1513a8534e6194bc90a0da24ebf03f6ee07ed981d4f835da10981400244f825ea600b8f80000e00452869146cb5de3385647ddd5a7a0de611ddb372f6b90d8b2e34e22cd488c34a228d785e3461d9d7b3175acc1d9b33000c3a601422802780713b3304fcf94561a60f0038391e64f472243198904b1d5c1c60ec03145,
0x12845ed7206f308ac8fbbc2674ef99cbbb66e28d968a50d20018703748ec7c3904c916104bb0ad70e04ae181c5647ddddb370005e18f8a10da214048a109427c1b4be05f2d40cb522f6d242bc5610b134420a365a29434bbb66eec19900006e6b6ad9410e40d2c905a6ae4803500528223436a6e4f82fcbb192b6e4365902e62494a0b14a210034838726b41b6cb0652ea308859fe70e0480200ab8610c01a20ab41f65f02864c079c50146f80558a03c2e625d8f087b9420663050b8c0eedc02c9680d84f0556400f8d500828a013a980221a6180480b82646887803e3e0000380198013ca18e107a042238cb0e203e3da4e6ee4b2bfa3c6861503798475ecc5591f7776cdde133a77cce5d83323461d8d785e34a228d488c34e22cd8b2e000c381ba473581549f5883781b002b4c4c41ac2d45023f64c1a13e01cd5c9014111a9f0222b10e4e04475bd17b6d48655446b2e07bcb005ac609c31019f07074414132514027530045e4351431c2e280a5c60775683e80401400d1032603d3182832007d3002780901704c8d10f007c7c000070024ec3613d0f71783ab5a0db65832975184e1c095c30872f81437c02b6e01617312e1c407c7b49cddc9657f478d0c2a31e10e6a8045ca1022782a86f308ac8fbbb5668eb5983c26746c5971a71166a4461a51146bc2f1a30ecec1993bb66eef99c80061c0dd239ac20e1c80286d0b21ac3bd8e093614383522f6d242bc5610b1344206f308000380376fb56dc327d282234ad940224d58e4b481fed4c8034d38ad152383b00dd4c0171f00001c009431c20f4083430a911c6580061d6e6e3b1fb84d6eda5bc5621c82227d0fcac4baf53005c7c000070025e4353430a8001871acb9765dad06d0185c43716f0c52484a9774d81b00286b0d05e43503d02111c6587101f1ed273772595fd1e3430a8e380b5ca1025ed7206f308ac8fbbc26740018724713ec7cb9174b2c1943797615b264df86c00ad5c9eb8a0281ac3455f113718e5d970fcc8c18a7c0889eccec27064ac4bab8e02c41806b5b3a77281490b1344243056317131c0f4240fec9d10002014014d7387024dfc38b1707ac4c17379060c4416dc30396ec3c4b706f2cc10db50752c41231f1ec28004a13023d4c0110d30ccb08200901704c8d10f007c7c000070025e43507101f1ed273772595fd1e3430a8abc6232007c6a8044c009e1bcc22b23ee29434bc2674eed9bbb3666ebd98bad66028d969b165c69c459a9118694451af0bc68c3b7bb6380018703748e6b04f05500e0e48283d0a80dc3903b00dd4c0171f00001c00c4719752c2a80061cd0c2a01a48e6c52292f4868c120a2f47e6c124818ea600b8f80000e0040030ea96154d731707ac4c1731105b2dc1bcb30432c41231f1ec2800489f0a80100500311ac801f2af1886a8041ad12650c36a130225140275300402405c1323443c01f1f00001c00cc009eecd99baf662eb5980a365a29434fbb63868c3b1af0bc694451a911869c459b165c0018734307a1500713d3324eccc4561a6d4c24d8f0b21b0028711bc1ac3ba7b1449e42aa770a89d429a730cb6143857e07e9f0222b11fed244c1413384fccdc5f4d2d684a38702570c21cbe050df00ab1e10f6e0161792146a8041ad12650c36945009d4c0171f00001c0086f308ac8fbbbb66eec1991b165c69c459a9118694451af0bc68c3b00061cd0c1e89f0a85549e19389a4f00014407a509adb49130030b886e2de188bb84c924256458412ea308360052e625c388de0d61a13d8a24f21553b8544ea14d39865b2e1fabf03f4f8111589752f242ba9802e3e000038016f8056dc02c71c05ae508170e04ae184397c0a18f087354020bdae40de611591f7776cdcd8b2e34e22cd488c34a228d785e3461d9e133a760cc80030e6866b04fb5a128826329d527864db02286b408da401999879e630509680d84f00914216e57038,
0x1036c8c18a7b33a82c25c27064e380b10601b7281490b1344243020f16a83450cc703d0903fd2814ac9d10002014014d731707ac4c1731105ac7c7b32007cabc621aa01084c08945008434c332c20802405c1323443c01cc009e5e4351431c21c407c7b49cddc9657f4785043d753005c7c000070020f4083430a911c65b491235445b4b10492cc10cb706ede4185b5074dfc38dbb0f0e1c095c30382800489f0e41bcc22b23eeee19b3b066429434bc2675eed8e1a30ec6bc2f1a51146a4461a71166c5973bb66e28d96bb3666eb5983af6620018703748a6b03f00c2e21b8b7862924256cb87e6b61c8bb84c2ea30a4584170e04836005b8610c3587797c0a2c28702e625d8f0874f8110d500871c059c5014710081588ff6f8054d6819b94206e303bb881e6dc02c9680d8bc86a0e203e3da4e6ee4b2bfa3c2821eba9802e3e0000380107a041a185488e32da4891aa22d8bdae45647dc37984776cdcd187635e178d288a352230d388b362cb9e133a77cce5de338760cc80030e06e9144f87215323423d910ac5c0063551005bc2445918f2391d93e01d64c1a13d0f64ec363572411783a945009d4c0171f00001c009790d450c7087101f1ed273772595fd1e3430a85ed7200061c0dca03897169f4b906d2e85d9ad872240504adb5a046d5813b48033318284c20bb2d01b09e012284433532f556c98b1f0e46b02a83b00c51402753005c7c0000700250c7083d020d0c2a447196f099d3be672ec1990a365a2943480061c0dd2385502ce3c4adca05365c3f4c7046d6ce9c930c758c5c3274400080500535cc5c78b1310cc4457a7c17f20c6cc7f0b11f43317615a1b00286b11adfc38b7b06ade4185bb0f16dc2e5b507484c0880901704c8d10f007c7c000070025e43507101f1ed273772595fd1e3430a8c804455c1a8d50131ac0ab30027b1f0e4ac8fbbc26741bcc23b3666ebd98bad6600018703748e2844301471616ae3096b260d2618276ae1022da7e28256da40984f82fcbb08d076018a2804ea600b8f80000e004a18e107a042238cb0e203e3da4e6ee4b2bfa3c6861509e8458b0201aa0263581566004f6a65eaad93163e1c9591f777cce40030e06e91c5086b11a055be877b7013ac287096a065591f7760cc8001ad1421ad3eb48130030b89f62de3993e8702e656ac207790029dbe015b7013a5a81969256ca009407601ba9802e3e000038012f21a81e810686152238cb358155a997aab64c58f8722ea234bdae45647ddd8332000c381ba471421acbb08d0185c4371731945bc244920572382138e02ce280a5ca0537184b4c704730c13b5b0ead5c2045f0d916d3f13a01c51402753005c7c000070025e4351431c2d0c2a13d08a4fc63c58100d50134c009e5ed722b23eef099d3be6720018703735a284359742ec5004a0224f66753e83464e882c905a71c0580100a714052e502900a53ee309698e08d8ca356228ce618276b61d6aaa62a9ac39ab8408be1b22811e8901858a0b78b69f89d00eaa0244a095b6900665a04eb72055be8c24f25193bb524eaa05399ed076018a2804ea60080480b82646887803e3e000038012863841e81088e32c3880f8f6939bb92cafe8f1a185427a1149f8c78b020190088ab8351aa02698013da997aab64c58f87268a0ce588246f20c2da83a6fe1c6dd87869a4a25c982358155c3812b860713fae75647dde133a77cce5d8332f0e509ddb3776acd1d9b3375acc00030e06e91c5086b2ea2349a27a04563c33a7928d228231740185dc5fa7d0689dcb71731949d4b7a734825c43716f0c5658345920b5238214920561a80286d10ae380b38a028e1c095ca0537184b5c30382800489f0bb31c11cc304ed6c3ab5708117c3645b4fc4e8071410e55683e945009d4c0171f00001c009790d450c7087101f1ed273772595fd1e3430a84f42293f18f1604035404c6b02acc009e9fd73f87,
0x1aba332ab236a9ab11210714821550981128a0108698601202e0991a21e00e6004f2f21a8a18e10e203e3da4e6ee4b2bfa3c07001c1b84107601ba9802e3e0000380107a041a185488e32d591f7760cc8bdae4784ce837984776cdddbb35766ccdd7b3175acc051b2d14a1a7ddb1c3461d8d785e34a228d488c34e22cd8b2e000c39222460aa034838e8212d960e9384203058c8f500802ac41bcb2215801a204f81119301e6442cd589c898c1426105db881e48698601202e0991a21e00cbc86a0e203e3da4e6ee4b2bfa3c69898eaa234216644a18e16400f8d500835a099aa8bb8b2116ae8cc07001c1b84107601ba9802e3e0000380107a041a185488e32e6004f784ce9df339778ce0d8b2e34e22cd488c34a228d785e3461d80030e48c90c9e89f0ac5459301e6442ccd500835a09e630509841744f0726ae2489d00e8b69f8a28046584100480b826468878032863841c00706e1041d806ea600b8f80000e0041e810686152238cb3461d8d785e34a228d488c34e22cd8b2e784ce9df339000c392055e2804f91f34f2781c8294bb17c6b0378a0012edd9a8a365a2943480061cd3dab09e0e41c51f01a2826f524818ea600b8f80000e00520855000c39222464841c40489f0a028410cc70472c8289ac0106ac1f32114a008050056c54a450a0c03682c25a0f3e6844c8106154d6c7e93a01cd58e93462f290d6313d1565048b13f28957965d4e36484c0894500802405c1323443c01cc009e50c7083800e0dc2083b00dd4c0171f00001c0083d020d0c2a44719628d968a50d2f099d3af66268c3b1af0bc694451a911869c459b165c0018724448c9042a81b41aa250584b41e7cd0899020c2a89d00e27a2ac9f9444800691f8712826f52184148a1c923855426044a2804492063a980201202e0991a21e00f8f80000e004a18e107a041a185488e32c0030e06e1040713b30e4fcf593d28651402753005c7c0000700250c7083d020d0c2a4471960018714047e1c40617108e5dc2648c15322c2096f0901b0029751852391d86b0eee1c095910ad64c1a5850e170c21a7c0892f81438a028e20102b11fedf00a97312ec7843dc60777103cdb8058278379aa0106b41335727ad546a34912357cdbd5d1995447cf53005c7c00007003300279790d41c407c7b49cddc9657f478d0c2a17b5c81bcc22b23eeeed9bbbe672ef19c3b066468c3b1af0bc694451a911869c459b165c00187037486104061770de5d4d19734345c50cc9937ee280a5c63965bcabb230629eccec27064e380b10601b7281490b134424304c703d0903fb274400080500535ce1c0937f0e2c5c1eb1305cde41831105b70c0e5bb0f12dc1bcb30436d41d4b1048c7c7b0a001284c08f53004434c332c20802405c1323443c01f1f00001c009790d41c407c7b49cddc9657f478d0c2a2af188c801f1aa0113002797b5c8ac8fb8a50d2f099d3bb66eecd99baf662eb5980a365a6c5971a71166a4461a51146bc2f1a30edeed8e00061cd58d609e0de2fcbb0944fa260350050da21ae502998e08e13832828265b026a6b61d4830aa8c88222f86c6ae100ba8c227403a2da7e6f80549f8c727a116dc04e8b02025a8196a8098d607e70e04ae181c1400244f872692244a087aaa22d8a2804ad07fd9610401202e0991a21e00d24818ea600b8f80000e0066004f2863841e81088e32c3880f8f6939bb92cafe8f1a185448e15437984784ce9591f7760cc9ddb37146cb452869000c381ba450e40c40100a644404028cfb3890d888af4f82fe4c06f8fa198bb0ad6584100480b82646887803e3e000038012f21a83880f8f6939bb92cafe8f1a18546f20c2da83a5647ddd6b30000c3850b566c3056135cb0da2183197615b2484a86c00b65c3f06b0eed6c905850e0d58e027c088e1047ab11fedf00adc01b96e0274bd1652d41e31d146c544838a0294944fd1d169718e5a10,
0x10852481586a00a1b53e80901704c8d10f0065e43507101f1ed273772595fd1e03800e0dc2083b00dd4c0171f00001c0083d020d0c2a447196df00adb8058e20105c40f2e280a5c6076e380b5ca1022780d86f308ac8fbbc2674ef99cbbc670ec19900061c91cd6a7d0e0281080c1a4e290859fe008028018566402c59109d64c18cbb04b918136470429240ac3500563e1b436a7c4f81bcba8c270e04ae18436282de5f02faa0349a90e389a2100480b826468878032f21a83880f8f6939bb92cafe8f01c00706e1041d806ea600b8f80000e0041e810686152238cb6f8056dc02c710082e2079714052e303b71c05ae50816a809a6004f6900665a03613c06c379845647ddddb37760cc9e133a77cce5de338000c39239ad2821bc061713ec5cd4596f1cc5dc5ff53005c7c000070025e43507101f1ed273772595fd1e3430a85ed7200061c504ba27c0de2660a8cf20c035888652125353e86d70e04ae184397c0bda9039ab41f58f0a4a4c281080c02167ea0f97600802801856702239bc830b7a2f6da90c64c2e25c1289600ceb11096982e9a20736442262f86c8a047a24061abc2489d00e8b69f8a280421a6180480b82646887803286385ab027984175ad02398c1404f01b27a26c9f8eb8a61d18d930aae41c1c00706e1041d806ea600b8f80000e0041e810686152238cb5647ddddb3776acd1d6b30784ce9df339000c39239ad69c5003284c2ec12e458670d4016c70490da9f0bc86a0e203e3da4e6ee4b2bfa3c686151c3812b8610e5f02f0de611591f7776cdc0030e13e6b58fb534fa1b4b7a7404565832a792665ccae27747e9ecdd27337363c2cc851b56249f5811aa1b00286b0965dc5f9790d45d46137c02b6e01609e0361c407c7b49cddc9657f478d0c2a27f5ce1bcc22b23eeec19900061c91dbc38063ee1988a7c0ca034848c62163148383285429a1303121a6180480b82646887803e3e00003801000c3991b27006158061751e05cc651710dc5bc3148014f23821492056df00adb8058e280a5c6076e380b5ca1025ed722b23eef099d3be672ec1990002f027cbb06b096334a08e368a0cda785268e145a982f6a8098d601b97e12a5d8be96608658824140024a280498013ca18e107001c1b84107601ba9802e3e0000380107a041a185488e32dddb3776ecd5d7b3175acc051b2d14a1a40030e48e2780d8770d4016c28700da3593e044562401a48d26a438e268842809f89e89b8a61d1a78566f8056dc04eaa22de5a83c62a2422d092a3a2d2af88942006d9183141612e13832b940a48300d98e07ab18b82162688486041e2d5068a164e8821207fa502940100a6a8c62aba3700a6baae23a63688d8b83d6260b98882d63e3d99003e55e311ab06f3540210981128a0108698601202e0991a21e00e6004f2f21a8a18e10e203e3da4e6ee4b2bfa3c07001c1b84107601ba9802e3e0000380107a041a185488e32e588249660865b8379762fae181c140024379845647ddd8332784cebddb1c14a1a4d187635e178d288a352230d388b362cb9ddb37146cb5dbb35766ccdd7b3175acc00030e48e278d601b0db6583435b2121a802c5f0f61b46b13c4fc9f022141404ac4e34524c8514021790d450c7087101f1ed273772595fd1e03800e0dc2083b00dd4c0171f00001c0083d020d0c2a4471976fc8738e02c1bcc22b23eeedd9a80061c284d6556ac572e2db4f0ac056dc04e6fa30a5a83c2e80318a8902ee18e8e8b49240ad0801b71c0590584bb940a48300d2e6270b887c98e0788486041e2d5068a190e76e3f9d92de37d93a208481fe940a50d40140100a0da35ac50fbb042e4029ae4f8111c38127063398b83d5625c1bd8356260b98882db86072df90e96e0dedb85c9660865882463e3d85000913e1599003e55e310d500835a099aa8bb68c418859918b2116250ae2781c9a710747e3e09fa8028245eaf9b7,
0x10113002780061c6b13e81109922c339760961a80286d0b2e1c095c30872f81409e1ec5e43507101f1ed273772595fd1e3430a8abc5100061c6aec7b1f098132458672ec12c350050da166c70494f8111c3812562402e18436a40e65f028ab41f58f087354020d686513c06cbc86a0e203e3da4e6ee4b2bfa3c07001c1b84107601ba9802e3e0000380107a041a185488e32c0030e48e06c5eb142d0c6cb4a7a045610858040149e450c811e000d103201105d0063261715705d96f1cb58857c5908a4f04131f0e29cc6e9731385c491a771f49d49948717962c5406c00a1ac2597717e9f4383830ed6fc46cba0a4d38329410ded501300901704c8d10f007300279790d41c407c7b49cddc9657f4780e0038370820ec03753005c7c000070020f4083430a911c65b7c02b6e01609e0360018724735a194069090c042c629070650903fc260620080500517ac6cb4a7a0449e450b1416ec80441740195406955c1c05bcfac4d1064f8073221135784945b4fc5140210d30c02405c1323443c019431c2d50134c009ed200ccb406cd5813cc20bad4d8bc5710556c98b1f0e29cc6e9712465cc4e4871789dc7d27526562c543830ed6fc46cba0a4d38329410de1b00286b0965dc5f9790d41c407c7b49cddc9657f4789f43809e0360e0038370820ec03753005c7c000070020f4083430a911c6593b1720018724735a4f0410c0422280859fea4e2900030e63cc558d00517a030b7b692ea2853c0224f65a58d237aac99229a9907001c1b84107601ba9802e3e0000380107a042238cb4ea4c93b8fab162a1398dd2e248cb989c90e2f0360050d612dc1876b7e2365d05269c194a086f13c06cbb8bf4fa1c03880f8f6939bb92cafe8f0bc86a6861500030e48e6b49d8b901c4fd0293d3324eccc145009d4c0171f00001c009431c2d0c2a00061c5022b882104294348002f11eabf5b30d272c528690006b04f322b8c2d4d61af0bc000a100613e4ed1f2420726b663d6364c178ac0a50d2000031ad2862d13f8a50d2000d683927b58857b5a14a1a7ddb1c0006b5588a53dfeed8e00055e6b4518c414a1a7ddb1c0006ad578a228de1ca10000e09e4ba8a1503e1ca10004ea5d44fb51f0e508000704ea5c44f350f0e508002732e225c14bc267400050cc6b940a440bc2674002e509f102141e133a0013184f85012cef99c80014330ae3096076ef99c800b8c27c1d85d77cce4004c213e1743cbbc670002e209f0f2095de3380013004f825038eed9b80014370c0e04a776cdc000a197e12821bbb66e0004fcbfb8610cf33b866c002e009f1289dddc3360012f04f89021cedd9a8001436fc478be76ecd4000a1976238f2bb766a0004fcbbb7e234c13b566800050cb91182f5dab3400027e5cdbd1160ddd9b330002865b83709cec1990001432d2dc04e058ec199000b7027c16036760cc8004b413e0d82e3af66200050db70b8085d7b310002865982121aebd9880013f2cedb88a074eb5980001436d41d02475acc0000a1962090863ad6600004fcb1b6a2180ebab4f400050db303a16dd5a7a0002865785b3c4ead3d00095e27ed987e02cac8fb80071d72c0b0145647dc0038ab8e050102b23ee001c45c5040049591f7001709c381211eac8fb8007097043c0ce5647dc005be7061d8472b23ee002de3810e4055591f7000df2dc81506aac8fb800b6cdec1a8305647dc005b46f20c00fab23ee002d937703e0893fae70009c93e2764e89e93c0220106c5971a71166a4461a51146bc2f1a30ec000d51ac010030bdae40005e0b91702ec5d0b700c012294348a365a0004f0a0012014379840001c03506c00a0893d9344f24cec785970e04ae184397c0bda9039ab41f53fae75647ddddb370000e52389f35a9f036a744ec9c98f871072d4c36d5a0fac78525261408406090b3fc010050030acc8058b14160c884eb260c65d825c8c09b20053c8e,
0x19803f81e8100d4015a18380da2165785b1400244f81e0721d22c8458a426e2615507601a239522862d0a2804ea605cbca4f4f82fc3885f63c4e6118e969e06d8d0d183e4700413700e04f8f82a61c004001ad2ee41c9e82800e0dc4003d278d501334803330012cb406c0ec0375302e000d6c4d8b00e04f81e0ece08aa5bf11a278048a111d6287dcba0a45cc761751db1e87717949e9f05f8710be0209b807027c7c1530e002000d6977636d3c0d81969234a5a036aa22d84f0094880685088c486a025c12807a755a60ba6c0c681c0114825111f9eb8c882a2811f89a20c9f00e27602e2da7e28a01124818ea605ca18b463c4e6118e90104dc03813e3e0a9870010006b4bb90748c5009e00b00e0f4c98370aed6811b48033318284b406c278048a10220ec03145009d4c0b94316801c09f1f054000d697763e4f22603802215c1b0076902601e8100d4015a18380da2165785b07601a239522862d0a2804ea605cbca4f4f82fc3885f0104dc03813e3e0a9870010006b4bbb1f8980e050811034904b1a4516c90c7cd5c1a954048b5404c0d803a3f30ed204c4c01fc0f40806a00ad0c1c06d10b2bc2d8a001227c050390051308ec480c20ec0324903111ca91431685140275302e5e527a7c17e1c42fb1e27308c74c81160c54684181ce0209b807027c7c1530e002000d697720e91a2d13b01601c1b84007a4f1ab0276900666105d9680d81d806ea605c001ad8b51341c09f01429c350056f805436a7db700b04f009142092580336881cd3e0bf0e217c0413700e04f8f82a61c004001ad2ef20224839004281080c12167fa938a400802801a206282c193063644275900b190029e4902b91c10a4604d0d40158f86d0da9f53e0bf2ec079c7016714051c40206f8056e5081b8c0eee2079b700b04f00914212a5f02f358045a9039ab41912205548e06c1c00706e1043880f6ee4b01e8108f693abfa3c686152238cb01202c1d80682646ba980221e00f8f80000e0040030e002028028cf006299889ba8563aa0a099b023559305e20c2a9bc83027403ada88627a8025803389097da22504f47c0360050d612ca280401202e0991a21e00cbc86a2863843880f8f6939bb92cafe8f0a087a47e3e2a6a324866d2a9ac855e28e631616b4752b116527e20e260d26900665a03613c0245084a97c0bda9039ab4190d6011aa22d92205548e06c1c00706e1041d806ea600b8f80000e0041e810686152238cb3560780030e2ec07867b1105b0504ccb143841806b454be425b34494004f00713b0508406090b3fc010050030acc501e32603cc8859b2007c5140210d30c02405c1323443c01cc009e50c70d4d4645043d4c2350d58e955e371318b0b5a3a9588b293f107130693480332d01b09e012284254be05ed481cd5a0c86b008d5116c9102aa470360e0038370820ec03753005c7c000070020f4083430a911c6580061c6ac0f28a20c2a8a18e1420304859fe6280f25a03613c0245084a97c0bda9039ab41900200a0061580480b8264688780364c07a631616b4752b11656442ce611a8358045ab1d2abc6e12205548e06c1c00706e1041d806ea600b8f80000e0041e810686152238cb6400fa6004f000c38d593b0500a25f84363c21c4f009142072e11005601113e811354020bc86a6a40e6ad0644881552381b07001c1b84107601ba9802e3e0000380107a041a185488e32c0030e3580442148f194e280a1720197185a9770c65c43732306324815c27064e380b16f1be41806dca05242c4d1090c131c0f4240fec9d1017508c0080548b0ce014d706a00ae1c0931707ac4c1731105a1b46b5c30392dc1bcb30432c4120a001227c43b1f09963824a130225140210d30c02405c1323443c019790d450c7087101f1ed273772595fd1e352073568322440aa91c0d83800e0dc2083b00dd4c0171f00001c0083d020d0c2a447196c801f1aa,
0x19680d84f0091422b43601d4f80281d806ea605cbb80207a040a18280006b4bc16f0143341c01e28256dad0236ac09e6302998425ae5816b8e051c782b716109a40980d40143880f6a60bda385168a0cdbb81f97e12a59821962092d981d1400244f811076018a2804ea605cbb80269e02c1e8102860a23d8c8900566478489261893e00a0006b4bc16f0d807409806169c7da600035a50c1412006c01ca19ec076018a2804001d49abb5b2800e01e01e01e1c002b7703e1ac565b303a2800489f0221b40544c23b1203083d0204e80745b4fc50d4613f3ea4f4729411cc5140275302e5dc0147b1911f077c802b2000d69782de9f0050d80e0015be0150d612edc02c0005d8bc4810d827c088336881ce5888607002ada03013c025bc0661422b4bb8020006b4bc47d8b51262686d01464c1e01e286a309e8e52dc030ba81b4e6374b989c2e248ec58a890e2f0360050e20453e80b7061d9ad0236a8099c20786f8055a40190d612edf88d98c14260025b80252dc02c9680d8bc86b13c0245088e974149588a528a013a98172ee008001ad69e02c89f1e0269e8110060369e450a752649dc7d0006fae153e0700db629391750360cda207396221a2406107001eda0302740381b9206f01989f9f527a394a08e68f83bc1d80628a011ab027984175ad02398c1413e80b6a809a600256900665a0360d8014388117061dadf88d7081e2e00946f8056dc02c0d612c4f0092ee008bc86b14223a5d052562294a19ecea605c001ad69e0f0b781e01a434a710b3284248d9071cf07868c213990646831b2d2c71203142d09e81158c3bb61085a79143224af4811e09d4992771f40209b90f007c7c0030e002001beb854f81c036d8a4e4018ba81b0185ccae9712425d55416f54f2249fc811b1219920002ec5e1beb857041c4088db2e2388b79180e00153a96b0da2a139adcb20b7ec223db143ec0017669e5e0353496aae093e80b01a42ca810932b0acbbc2739ac9831b2213b24815c8e0841a80286d150e0c3b38e02ce280a5bf11b72840dc6076434a709e013078688a111cc6c0dd8a1f72e82934e0040f4081070169f05f8710be50c5a00826e43c01807027c7c1530e002000d697700424da101088e548a2804ea605c001ad2840f4080050da758358fe6ee07e60826b66075aa8801400241b00713e0781c8748b21162909b8985549e0022820441d806ea605e3d0ee4f82fc3885f0104dc03813e3e0a9870010006b4bbb4e0780084c06a00ad24ad86d3acd4c17b7703f2fc255b303a2800489f0220ec0375302f1e87727c17e1c42f80826e01c09f1f054c380080035a5dc1e1410220a035005684c3436a7c07001da915b06e15da40199680d81d8064f82fc3885f0104dc03813e3e0aa26884a948c52301a48a1e92191747e62120916492063a981761c004001ad2ee0f0a089f022034869fd2165421597764c1788491b4863c91f987ac4425ad02398c1404f009832340508246282c258033900009aa17c6881ce2f86c8b055a2406107001c9d0c306e1022da7e076018a2804ea605c878030104dca18b400e04f8f82a20e02dab01161c004001ad2eed381e13c2800098db7703f6cc3f57e07f2b81c47a1dc9f05f8710be0209b807027c7c1530e002000d697713e1ada182800a1ac2d06d3ace280a37703f7184b5b303a2800489f0bb64c1a4c304f1e87727c17e1c42f80826e01c09f1f054c380080035a5ddab01100a1ac4c06d10ad24488a00120d80389f0140f4a3c5b4fc4e8071411084fc41c4c0220e483a3f3615589855116f52918a460164f41434f036c789cb1a1a2c54684231d307c8e4181ce0ec03145009d4c0b9431685e527a7c17e1c42f80826e01c09f1f054c380080035a5dc8380b0f4910de83d62690c8bc5340450005f5302ed3c0db1a1a307c8e00826e01c09f1f0544f41430e002000d697720e918058806a80981b007,
0x1001c7c0100835a000001aa000429a106a2f0003a98170006b40002aabc2488400d27403a2da7e216540869fc20e7ec9f8eb27a26e1597784a96e2987464c3f19016d07007acb095b202a5c70166b408dab02771008036011b9420663050984176e207913c02450805282075a401996801c0413721e00c03813e3e44d3d0000e20324986e91a11e401218fc1f0b800a28a013a98172ee009a780b07a040a182861c004001ad2f000014dcb02d31c11b8f056d6c0306a00ad1c28b450661b456cb30432c4124930dcd200ccb400e9e8000710191f83e1700145dc0100035a5e050805454c50b43132cf6103bd833b2df00a86a00adec1adb809c1b456db70b82800489f06c43c0180826e01c09f1f226c38008002ec5e23f8704f72d003877b0a6edbe0154f008adc04e4fa2625a819692019ad02398c0a53b8fab9605ac59db71e0ac350057061d9a385168a0cc368adb7e23e598219620905000913e000bb80290c48e4986e4e625d3a89e0e2030b800a0006b4bc27a0000389e87b2761b09f8838bc1d62605706c01c1c8cd2820741d80628a013a981769e02c1e8102860a0001ad688d19adb4900c04c03000e3e7a5230fd48a192ad8396a60be5f843b84049c3059abc24aa7979b1c4ce2da7e68e1453c02227a26e5988a4863c93ea7daae41e298744ee5b2db035070078a081db202a5bd0586b408dab027710081aa0266900643601198c1426105db881e6600259680d8a2804ea605cbb80269e02c1e8102860a23f07c900486468474e625d3a89e0e2030b800a0006b4bc27a13e00034d7f0a76c80fa741c4dd807c7b192000bc1710e2030061755425cd5547c4db22938870030df00ab87024de4185b809c1b456dc30396d41d0a001227c1b4b5032d240a1770045bc0500035a5e0b800a2b45c80648014e5d46106a00a000bb1782dc5c0363866fa1c00c00d2167e08499521a5388391c82c952139cd83c345899b36442258d9300104dc87803e3e0018700100157c0354eaac91c001370128a88780300e04d8a0b76266cf8f9e948c06aa7a604822ae250ae47e6d89e27eabc4f62d0406ac051228b64863e6a809106c01c1c8cd68e145a2833966086588241400244f85098e08dad81b2820741d80628a01124818ea605da780b07a040a182861c004001ad2f05c1a48140185cd5697542b24cf048f3be1c01638a0297184b4c304e5dc0116f014e380b5ca0522800489f0a0000d69782e1319ab01401a425491071d2434fe90b2a10889cc2b2ee0209b90f00601d823261f9c7c89b1f2689e81158f0ce9e450c8a08c5d0062752de9f41a2772dc9cd20973195658345920b52382106a00a1b456b8702570c0e38e02d728148a001227c2830e002000bb1782dc5c2633567161c01600e27a1ec9d86c27e20e2f07589815c1b00707206c1d80628a013a981707a040a1828282074001ad2f05c1a4b5b036192ad8394883f5a982f48e4c25f843634b76e10124f408ac501b70c3093c8a14ea27cba00c4ee8fd399b94fa9f4b995cb124fac08d590a368360050e20b5c08726f20c1ab0277081e1be015b7a22eda8860d612e6105db80252dc02c13c024508249704a2580336982e9a20738a047a2406127403921a3627e3ac9e89baae41e2987428a013a98172ee009a780b07a040a18282de028001ad2f05c0a035b07206c061732ba5d4d148927f234c0b840f17004a3880417103c8002ec5e0b717013e1c4168896467352314984c6578f8000104dd870010005089dd5f00c424151cc8406518e1b5214036ac31521246c8694e20e471a812a8323420f0d1978240041376282dd8d93013c0248780300e04ea80d2aae41c5084ae3e7a41c00797c0bd2301a06e15da915b48a1e9219174824591f9888aa8122688407601924818ea605da780b07a040a182861c004001ad6925040e95b280079ad0236ac09da40196a69f01ca7d98c1426105d,
0x40690f00442c0210d00041c00909006000001fc84a0000010d0006521080400042c0211b83200c0010900639e0c80300041c00a5b01000590000001094001cc0100058e005001084020d00100058a0040010640183e35400260003000c80000b23540025e005000c700283c3540025a004000c500202513c00c004c00062404f0030012f00283613c00c004b4008024508030002780193761c004038050000200085b95c010000a100600f8f80200043c01013e3e0080000700a3d187001354000004ae008450d5000]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 11 c_P_3 (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 5 ≤ t :=
  size_of_unsat2 4 4 f_3 (List.range 16) (by decide) unsat_3

def F_5 : List (List Nat) := enc2 4 4 (rowFun 4 f_5) (List.range 16)

def c_Kw_5 : List Nat := [
0x1000afc00000000000000000000000000057c00000000000000000000000015e83a00085c000000000000000000000000000000000000000000000000042c0b4002bc000000000000000000000005200000000576000002ba0000000cab942a000000005700000000000000000000000000000000000000000056e084002b6000ad400000000ad00001d566ac958800000000000000000004eab055e00000000000ab8000000000001000042800109aad55800000000024aaca80000000000000055400000074000000000000000000000055200039800000000002a84248450820f000a9c00000000a9952aa454600000000000000000000000000000000000000000000000000000008380020d000000d22a20000000000000000000000000001508fd54068c0029f0000000000010e000d100053c6840000010c000a78001b80000000000000000000000000000000000000005e000830a700000082c00085000468000001f80007d8000000014e800000680000000000004e00033e6794e00000000019000232000000001720000019d00000000000000000ce0003360000000041482504207000a6d4d206532a614b800000000000000000000000000000000000000000000fa52c000cd20500000000000000000000000004600014d000a54002041360006da03000000420001700010100000000000000000000000004021c81ea005283e40009a3fe000a60003320005b800296529498000000004183c1b4000000000ba000ff2923300000014952265d48000290000a3a8f1b2518cb1fd000a3946a8c5160000000000000000000000000000003f87ec6c0d700000000000000001450d6512a20001953f4651438000e2a180000000000000000000000382855083e00028332600000000504354000000003dc4ca81000000a2a801a800000144000000fc9f8324644c81f70003d80027f2869f93e8000000000000000000000000000000000000000000000000000000000000000000000000013e00031e0940009800000000000000000000000000000000000000000000000000fb01f0001bc00000000000001420009ec0600016c000000d30000000018e0489e86900031a00000000000000000000dc0000000000000000000282000fa8100002d400000000344000004f20453c27700000000000000000001f41687ccc600000062c0000000045c0027601c9d42b0b31647c8f88000005000d18a12e9d0000003e00000000027e0e5399ef4e4000000003dc000000f50da2588b1891e83cc790d00009c40009531000000000000000000000009c000000000000000000000013780000000000000000001370f10000004a13e00000000000000000000000000000000000024d3686c0004540026c00061c8a1ed1e024800000000000589ec0aa0000000000000000000000000000000000013580030c2c02a18530812c0000000060d3500022600077800000000892690007ac000000007a8001e91dc2082e13d3d0000002680d66089e13b0d44e80000000079cf3000000000f280000099c9c891302600bf97e000790001e34cc78932800000000000000000000000000000000000000000000004c8000888af0000000000000000000000000000000ed0002040000000033c5703b0000000000027098c00000000000000003c2000000004c40002d9e00000d4000000009848800021e77c000000004dd300000005f40005a0a63b08725f000978ef1dd094000000000000012ea5c21a0000025b2183ac85936000770be17b26a000000004b4000000000000012ca583b64d0bd25700000000000000000ed0ea3b22b40010a19c4ccbc8002649592a9d800000000000000000989303ae12400000212758400004a82b129a520003a4290cd0fe000978e8090330002510004b88425049e4b4961073aa0880c017050058050090160200281c,
0x13a8000000000000000000000000000000000000000000000000000000000000000000000000002540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005dc0000000000000000000000000000000000000000000000000000000000cb49a000000000000000033349892d9900000000000000000000000000002ac0000000000000000000cc400000000000000000000000000000000065176494924551d3000000e92483a25d4949280000019800000000000000000740e792739c000002472e85cd978e70b200000000000000000000000e12332e65acb195b2a39a2a522a444860000000000000000000652ca19380064cc9400324000000000000000000000039890991b22642c80348681cc2408317248272ce51c963e9011f80063c00000000000000001c824c5c4e39c611e5c09296f1ca414b70581c871400000000000001c447c8f51e31d4768e83396d192c70b631b058c68470004725ac33124386c6491803630c5d8b000000c558a3136240000031102800803000384c400380102a8e04682761e001870000000000030d00000000000000c30000000000000030b000000000000000000000000000000000614000000000000000030900000000000000c20000000000000030700000000000000c18000000000000030500000000000000c100000000000181b0200000000301600bfc00000000bf97e8000000017e2375f6be97caf81c6000002f70000000016a2d200000000000000000005ec0000000000000000000000bd400168000000328000000007108c0000000000000000000000000bd00000008e00000000190118e08000001440000000022c0f0002ce0000002608a11000000000000000000000000000011459800000062000000000fc06c002360000001802f150000000003800000010418e48800000046000000420000000003701e000908000000ac28034000000001bf0000006304f2ca0000000009cbcc000640fabc80000037c000000005e240d7800037a0000000000000000000000bbc0000000000000000000001770005da0011a8005d8000de06300000000000000000000000000017580018a000002ea468135198000006ec001ba000224262e9000000000330826e40023200000000000000000000000006e1740001880011880014e101738000000001f8e1460001732e500000000164204000002e436e000000c300058c000c2086b8cb10000000a81f1610006d8000000000008096000000117ae236ab84001b4366001700623640000000045c00116adf00000000000000000000000000000000000000000000000000002de000000afadd000000af0c10000000000000000000000000000000002ba000000002b829880000000300002dc4582fc308005b6000000574568a80000045200000000000000000000008a00000017c0016d0000f80d8002d90000005e95b2b4b60000000000016b8e044eb5800000178000000df000b540007b0f4000ac80000029452120000000002d4000b4cd89585a4000000000c0b44441b0000000ab8a335e0011300014447c8f000000b40000000000000000000000167800000000000000000000022535c6b45da240000000002e000000000000000000000000088c000002acb3966800358284aaa22442880d5a1f0006a85d21e3520016607943a0000000000000000000000000000000005510e000436b2d650001401e164ac8000b1cd4077000000002c634e000000ff1bc000000001ba4748e2c500054d6209f0ec8687f2c32a446c3a8000000010ca18000699611a50000000000000817c098000000004f00d000b04a88005800000000000000000000,
0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095a4e00000000000000000000000000000000000000000000000000000000000000000000000000178]

noncomputable def c_K_5 : List Nat := unpack 11 c_Kw_5

def c_P_5 : List Nat := [
0x125884c03000e3c8418710b47206c0191d01200e1817a8264ac0381400a2869a28a4260180071e61ccb084a3103600c8e8090070c09a41320c01c0a0051434d14521300c0038f30e65841cf58082165ec8497a20e4d21891d00406c029aa65a2519098693240a469b90d801c3586121a70e3d9eb0125ca941942ec054baa1d712506609c02e6825c1940976594b8a082de81dbe91696a088bc9cb4f2a953baa44eaa8d39aa2b3a819ca8f599a389c318d97c599bf1f396c6fdbd13f964481bc13e9606f8388c91480dc0381421e0029a28a4260183796b2f6aa1591d4f76b41d6af975ebe9d9afc776c01e42e0760beddb2fe778c04001af6efc790897200e1b4dc86b0c3230f647b3001bcb58006ee1c1c417543a01c36a300d6186431848f65fc3796b000ddc383822e68240386d2c41ac30c802791ecbf06f2d6001bb8706f85c5040070da5883586190079e3d97d0de5ac003770e0df0b7a070429f4e5a7b4829fd54f87244000382724e89d93c1793960208592c2124ac83906824048869c300806c049720062758709000e05087800a2e644001afe3c8463d9773d601c35a310da58a459eb9007a18fa1d628472111318323a08600820e5c884973216918388c96fa45a5a82270c6365f1661480dd059f8a3250d068d3a36511078d4a3ea043796b776c01591d4f76b41d82fb0006bc872112ee024b900821a4c4839722125cc85a468468740401b0062768b99142005907a8d41aa3105a8b00a2869a28a65a2518f1eb62c9a189181620795870902ec054bcaac4260188780000e0538faab4f28253ba084ea81d39a062ea600b997f2e25f8b797d932bbe45231904b8e3f1b58f88babf2df8f4184350070dabc0bdaa80de5ac003770e0de5bdb7f70ee52cea0601042c559072e4424b9c1b58a0200d80313a4351ed1732001c0a10f0000038f30f62e0110520c41ea340410908e41cb94174320200d80313a4351e10b47545cc780702843c00000e3cc3d898044148354621882841c0401b20c0200189d21a8ec85a392125b28b9f600e05087800001c7987b1100882d45816422a3507a8c41aa2d05a8a00084a9a28a0429f4e5a7b4829cd0327540e9dd042794129fd54f872440003857f2f2ab0e5a7c0425e00aa7b2d45dc32f872449fd5497b5500003816e2e05c8ba2724e89d93c71f55675158a4555ecb556b2c556cad54b2a54eca4d732e56abe3ddad0f0e488002b23a8c4fc39220009fd54b12f0e4880017b550c47c39220001bcb58273523ccd397434a4a0d192795c1345200a1420944f836b84adedcaac55875155aab552aa553aa855ec64d588d562c68d682be3c00959b1b35e5afa9122362bddd5a36146bc9ddb00760bed5aaf8001e1c9102734e3c8d292834649e5704d1480285090313e0d8d4b28b74ab6dcaab35e5acd682b3562378f002ea448953aa8552aa4d8af77568d851af2766bf1d82fbf76b4000787556aac139a51e268c93cae09a2900509f114284151a964e69d92dc55736d9549af2d66b4159ab11bc7801752244a9d541b15eeead1b0a35e4ef180baf5f5eed68000f0eaa55484d95e33c5200a34409c4f87d142314d4b2634ec90d2b23b7eaceda2a835e5acd682b3562378f002ea4489d5a36146bc8d8af776cbf9d6af9f76b400078754eaa186e285c0001e42e06198a17000078cc1585e285c0001e23046158a170000784c0d84e285c0001df3026118a170000778c0583e285c0001ddb0060d8a170000770bfd82e285c0001db2fe6098a17000076abf581e285c0001d9afc6038a170000760bed7f6285c0001d7afa5f98a17000075abe51b6285c0001d5a3662feed6800056abe18b7bb5a0000d8af762beed68000146bc9877bb5a0003142e05f18897bb0e0bd8957c80604cd09686275f5c780103a61edd97062946dd489106e620ea9797866302898a61b5f78757ee1f5ff8858062b604003ddad0,
0x1005c7c130072365ed542b23a8eed803b35f8eb57cbaf5f4ee17fbbc602ec17d800628024d689f686d249ea3b3965e00aa753405c448a734145bc2527933a9dd4d9751025cc2dd9011123025d8a14d2181fd841832002106a00edf00fdb806ce08105be0fae20145c41145ed5406f2d6ac8ea3bc602ed97f3b05f60004f9760d81c1188214e666d3b99f4f65393c8db4fa0c53a8b8b02402c3963b1e0cac18294feaa4003476f4c7dbc37e70c1b5180070d6108368409023b4388a99142c03796b000c5004b7d63ee18bba2e0125046713f3c04f47593b21b1647fc554511345d9433a4000a2009692d45aa83d43009cd498c34e628d686c97e1125b8c695e1f05000a35e0dcd19f034a7c44f80e362bddddb00766bf1d5a36146bcbddad0564751d82fb000d0cd54b41488440509f01c2843e4b50ab2b88a8a549228d793b05f6ead1b000012c3d8a1ab4205f0a100989a2eca09cf27e7389e9262767341e0044828041bad7072291229fd486a451f947ab420eaa9fea9c172a6a90076014a2801001d4989b15620c618fb46692d3523a0f5a60f0724494b84f80493b1544f5251432e0504b7945003d4c01000e3c42508b4448c90d070092762a89eb31286718a092427e410a2801ea60080071e212845232413ec2a89d009286714a096e27e5b49e8e328a007a9802001c7884a4647e7ac0ba4753491502a435309054ba3f52c0012432dad07a07b51c5888411cc190a20038f30e62a014859e5010424bc90b1d2434981070910a816c261410783b80021cc6d91b27006644050a524027d78cb33132b8360a10c628d793af5f4ead1b000b66d0da31ad31e53d581d168c626dbaaa35809dbd98f35691cd49d034e5d0d292834649cd78c99644805200a13e5a6e895072a6f64c09465847557aa761e4e0358618f6b84048a954e83954a0f55684156a1114218ed9072e3e195591d4362bddd7afa146bc9e42e07568d8003772ee1c49380821a76c8597b8624740101b2128c4839eb00a2840381421e0029a28a4260180071e010c399611d010424bc90b1d2434981070910a816c261410783b802036c9878322124c685780531f2497648e5d521973b95580e3d5e38b42ae195c38356ce015937e55f7455fdcb42d71d5ddc24296fd5adbc5636e9572b03a2d853f35b31cd5cfab524f2d3cfa34c4eed28f91ac04e6ad239a93a069cba1a525068c939af193334714c72cf30d79cbe2cd2ecb2cb846b2d8dfaa741caa507aab420ab50880702843c0071f0ca02454ab23a86c57bbc85c0f0981bbe604eed803b65fced57ebb35f8002d99770e21a95737b14a63c0410d26241c3f90b15642423c234390743b41b1bb05c3a31f160c64c1317222c4c3548b5d1215734835c91fd7107000e1b481498128cb05090f0014d14521300c1bcb5800e3cdedbfb8170ee50bb86a00a63cc7a113220010951725802086a4e2164b08492b000418874132560208592c2124ae09012a2e63d870908f41843500721a8e8369024225c9ca8f56ec3d2668e295c1345203721e0024c0946582869a28a42601b8f8650de5ade42e07568dbddad0564750001062ee1c0029af3200590799041a63d059f60008490851731e01c358610da40a3d890930251878126582840201b0067a28b99041c05906962416320049e58301fa0990600e0529a28a4260183796b000ddc383796f6df1c13942efc79081072c401c358610da40a3d8909302518780c658476099068604d03796b000ddc383942ef4d4838033d0a3002812624605870908fc6d63d0610d401c369629007a18a218a38a028b98f00e0503796b000ddc3837b6f85df8f4128320210520d2c406c01ac300a548000068320228eb1443001c35a2e0da8c23e9e590c61588a1863486e0a10783e1203796b0001c1bcb822ee41c049e502c83d1ea0d47882d1da1300c0038f21021a8e98e20e02c02401a0d47482d1cc13,
0x1f0e488000700dae0dc5b8f4f49f0b797d1420100db2d4fa02524ccd1c401c0a53451484c0371f11af2170000356008529610125048593f1d44f48513b26b118438380080dcab54b276c3c8a9aa04e6b43614338a924099450020ec02b424cc0f5247534705e00a9753005ccbf9712fc5bcbec7a3686a4c61a7314694f79a33daddc394bf0892dc634b309f2c4275b30c72bc3e0a001427c9d1af06e6c57b97b550ac8ea3bb600ecd7e3af5f4eb57cbab46c28d797bb5a0000389761484f00ba4751c9146c24328a904caa3f3f80012430ea964ec049413c44fd3293d3c24ed324654580d80203945b5a0f432c4f86a8139ad01650ce2a490265140083b00ad85383554d60f5247534705e00a9753d85ccc21712785bcf3c9937b2351948736f204db3942a0e20141a51a4e08101a31a0df00f9a916469c58dd02d3330b45c41153000edbe0fb2e80d5b806d2d0071b15ee5ed542b23a8f21703bc602ed97f3b05f60003897635c27c9d0152f29a8b89832ea4ecb993a2de4e6439b78fc584bb8a90e08edbf89c6f6045bc873b76486db833b6a5925b0b39640665803869437da30a46886c2a90b6a9c172a61486425518b1a66243f5882178484260da5382e4ba0aa502180208592f2123308387e83e54e0c8dc21e0038f923704082df07d2f6aa1591d4766bf1d7afa75abe5db2fe0006b41cb4f48ec558d89f70c0249c8070d612c3683d91a44e3f06a2ec8edc4028b882283796b564751de30100027dc3313640de1bd37e0e08ec0a9733d45bcf21750a85c434c832031f4afc8b0811fc1e86c4625e4e597b5500004fb866f0de9bf0702ec8ec0493d0744ec1a1410b24fc294580c11481ac4c0f2000a234969ed54a10374600101b8be072292aea02a9c65c0003a68cd541e24145c72d3cb224eec853ab204e6c7fc39220001c0bc9cb02a5c4c19794ce5d49d9732745bc9cc8736f1f8b09771525ed54000012d19bd3830e27a4020392bc0dc1ab5a048d3807cc61172e80d3c2606ed97f0000740f0d6d628a51784f9c602e91ce3a4524a90cb824138c8fce2a49026003a903c2867140ba4738e91492a432e0904e323f38a5080493b3d25051e93f4784f51d83d430d5005b500db3000ecbc112d2006b4212a278051ac04e2843e1a51e268c6794500292409f53005c7c1300723669c589a91646bc1b8a5044ef180bb85fe28d791b15eeead1b2b23a9eed683b05f60018a0093552d65791b02a5e4f49712785d49d9732745bc9cc8136d1f8b08704621b51817745ce1c0c37f138dec08dc30876ec90db70672f811cb61672c80cb520acd286fb4614956841d5216d5382e31e350c58d33121fb08cebc1b4a305c65906010424eb41f2a6de439b1a0e36d4b224602f2c01c2451b090ca2a4132ad10abd5617b528438380080dc5123f38914c1a44821911c9a90f0000ec02a4902642c2890d1d10608e37c03f6e01b34e01f2e80d03d430d5005cc003ad4036cbc11251400f53005c7c130072365ed542b23a8eed803b35f8ebd7d3ad5f2ee17fbbc602ed97f3b05f60018a00935a27da1b492767a46f5511040e00224602e0dc5124511c90cb7a412488fcb744d0b311c8583b00a92409f53005c7c130072360018a3436920f0a0a3d02e91c412451b15406f54a10e0e00203714490c722412088fcb6c4d0a511c7503b00a92409f53005c7c130072360018a3436920f09fa3c02a5e4f49712785d49d9732745bc9cc8136d1f8b08704621b51817745ce1c0c37f138de439dc30876ec90db52c92f811cb61672c01c3520acd286fb4436156841d5216d530a431e350c58d331042f08d2a41b4a50549690801041cbc4252a8dec08b201356dc19a4602f2c80ca451b090ca2b461475705fd4a10e0e0020371449042ba3f1c71641d44a09311c8510f0000ec02a4902642c2890d1d10608e37c03f6e01b03d430d5005cc003ad4036cbc11251400f53,
0x134c9042bb0f01904c8310f00050ce2f53005c7c13007358001931aa00627c1e03927a6984847a3685d89e000148c39bb0713680249d8802821649f8528b42962607906c0101c9d0076014a2801286714007526aed25a63526880f09e1e70125049b93f21e4ec86457455144ad4492ae000a234c6a4d10a113c0727400a9751025cc359771e05c44996f27b2002148e0992483117b5500019338f716df4bc06b318059068d34167e1089fb41e7ea8d91aa32b0697a23000c418921264c014ba1b621a4c4858ab8468720d8dd00806c01991000c498b31e00c43909008636c8d9393104e6bc7a1a319e6a4e81a72e8694944ae09a290c51b15eeead1b0006ec279542aa5586b0d512804e6a4c61a7314694f79a33db2fc224b718d2cc27cb109c280051af06e6c57bbbb600ecd7e3af5f4eb57c8a35e5eed682b23a80004f1ac354290c50c614002a5b0b314a745d9afc146bc80009e696ac0d69d124edd8da0700d11ec487872440018727b2ee6f40410919841c3f4191b80200d80536c00c16c2b2f2c88d131433d6486258418523c35c810b65c80ab1f29c5d42a58f06522c2038703170c21cbe046d482b55a16e9100b90d2ec42c652490268fc71b7c03f6e01b38a05971863a410ae90c6d55c17f1641d1710d31fc1e96f2529f418979396c4c8c5830521b1188712782941137b0236dc19cb2032d18518380080dd183540173000eb4e01f2e80d03b00bd4ce09454bc0f45db4801b2d00744c1d71282480702843c0021300dc7cb517b550ac8ea3bb600ebd7d3b05f6ed97f3bc602ef9810002844f44f9ad64e5d93da4636e556958d584e2b10701620c021058d64221c1068d321211e970baa4e1e28d91a82e1d215979000c9d8910e4244288631e646014db0082125e483a560004388510c8565e43597202a5bc94c8e1885d42a27d0625c434d9334522c205830531fc1e9793969e82c06c4621c49e17736cc8c50427158418041092650905cb2034ce1c0c5c30872f811b520ad5685ba4402e434bb10b19491c7ca490268fc7190f001c7c130070bce28165c618eabc545622bcd68124c611717c882431b55705fb540171641d37b0236dc19cb2032d1851c4a0926b0139af06e294111a31a12e80d1a7162694694c003a6a4594b401c5ed542b23a8eed803af5f46c57bbb05f6ef180bb65fdeed683c2606ef981000ea45089ea4061c27cd5039006c98d3031b060a53e0210d801d3d8680d618838a329263c2461864f219d3b8e54ea23d399057100a2e208a71c0e6e50e14feaa43796bf0e489591d4784c0dde30100027da3b7a64cc84bb9b606360c14a7c0421b003a7b0d01ac2587137b23489c981289e433a771ca9d447a7320a5d8d332c23a02401c1320c43c0071f04c01c2f388051710453942a1740b4b7b0236dc19cb20326b0139af06e294111a31a12e80d1a7162694694c003a6a4594b401c9fd5486f2d7e1c912b23a8ebd7d1b15eeec17dbbc602ed97f7bb5a0f2170000ea45089eb0e13e6a9a3a4670cc80d30152e63bcb79299186e8ba8544fa0c4b8869b2268645840b060a63f83d2f272d3d0580d88c43893c7100a2e208a55e2a1bd811b6e0ce5901935809cd783714a088d18d0974068d38b134a34a6001d3522ca5a00e2f6aa1591d475ebe8d8af7760bedde30176cbfbddad0001d48a113de3c27cd534748ce199017634c024a1a5a28242c9f8ea27a4289d93528a007a9802e3e0980385e000c3a23980322c984bb220dcc685a4ba03530822cc6116f0981bbe604ed97f00021c00c4f9ab2fe020869092164bc848cc20e1fa1295483e54e0c8dc01006c028126402d58d0b49800765d01a13c0285087c95c4540189d00e0528b92c42601a0990621e0038f88d778c05db2fe146bc9d5a360006ac5231561e5f89590720c0008741320c0853a9a34eea793c94db2c8d2c90c4b1430d39b1d9264f64791490e1293faa9,
0x135a0f13eb140da42c1cb2013e3404124602f5406f24511c9049244d0b250004a432968fccc13f21e4ec87555179144ad1450029240994338a003a903c6280e5a493c6983484d55c17e918654590740038f1422160e59035527a3411d2113860038f00821a2c8139a51a468c681a916469c58cc003b2e80d4b401c278c51af06e6c57bbbc602ed97f3b05f6ac8ea7bb5a0000d50a43582c4f6354016d2006cc003b2d00709e0142851c0380080dd0e34e4680ec02945002d344258907ce040e5bd358ef180bb05f628d792b23a8003a91426446a85203c4fa1b5ab80364d218d6a3b3a0d4c11b47032d141c4bf0892cc27cb109ceed803af5f4eb57c800288509a61ad0722851c030b7e0805000a70630c4f81ab161765d80f76cbf9591d4146bc8000a44fa1b6431ad69c8d06420a02c4180420f1a842c5590d3b2424ec2115128354451f1fd06c6ec275994ad66a1300c02401c1320c43c0071f04c01c2f00061cc898b00546401c369010d61324111191e248bb0584f66883796b001c79c5aae6fc1c0a11aa6449198ba2800e1b4b186b4676194e5933441bcb5800716df83832262e9ecd1049278742258a3000511a2346698d48a10393a015d200172780252283c282169239174865311fa9427e3b09d880aac1ee29035abc56e2d0a528a0052481328671400752078d5d9134f06e8708bb2353e9180ba7a0429042ba3f1c69141da431b29f55055e2b64f0f3d500f4d580f34801ad4c11b4d020d141c1ac3146ad0bd935d33082338b42a0f42fb4314511cc0249027d4c0171f04c01c2f4b109d2cc27cb718d2e4174bf0882800527f552ef9812b23a8eed800a35e4ed57ebb35f8ebd7d3ad5f20005203761cc9c3589e4e49d247a764f12d65ddc642a4c58d0b463e3458b98b6262599106e4260180480382641887800e3e0980385e000c3993cb296d2fa5dcc335685cbc90d1d042c74c180eb098503140aac88371aa2506b508cc208d300284b408371c165c50516e40fb8b098e2425b7d08523c35c8d1df2042d90f001c7c130070bcef9813bc602ec17dab23a80000183761d0ad552a86ecab03589e1425cc9403a27879e2c0606ac079aa00b690035a982369a041a2838ea600b8f82600e1781e85f68628a2398096213a5c82e97e111ddb0076abf5d6af90000dd870a196b306619ad422054ba8532e61acbb8f02e224cb793d90c0fe4704c924188350070da7bcbc9cb2f6aa03796b000d69bd38070ce2dc1b8f0e0c98fc20d4f8086cb2344f61a2498f02ec0553a8b82e21a4b99122de3b93b8fb4e63e8ba8544f236ec18298fe0f6428e0b120fa45840b1e0c8bc9cb4feaa7c39222f6aa00035a6f4e01c338f0e0c98369ef01041c641092d843c0010b0a243474000011c7a0ca0b3da1b25787c3586285000a13e7825a21168417cd78377568d851af2564753ddad0000510d50a488ccb41e9e301250cf194119c4fcef93d1d64ec86c653631647fc5344f1345db60284d5005b4e01ed20069ac04e694691a31a1330b44c003b2e80d1a71626a4591b15eef21703bc602ed97f0002886a8d732d07b2d44f9e001250cf194119c4fcf013d1d64ec86c653631647fc554511345d83c3d8d3408360284d5005b500dad3807b4801a6b0139a51a468c681a916469c58cb914f330b44c003b2f044cba0352d00709e01428417945003d4c011af06ecb08e809006c3c0641320c43c0071f04c01cd61b15eeed57ebc85c0ef180bb85feed97f3b05f628d792b23a9eed6800064c6a852003b7a6b0331080108300b10b0a283c4c2110de82c7b90d26041c244180eb4704f52213f0783bb14104c6838a4602f5585ed501bc9144724124914c2d44d0b25000493d34c90ca5a3f3304fc8793b21d5545e4512b40e00203746050ce2a1300c0ec0294500292409f5300402401b0f01904c8310f001c7c13007358001931aa00627da4b4f6aad301e1ec,
0x1146bc9daafd776c00000033565cc780152ea150b88692e6448b78ee9161023f83d90a380bdaa80005e1bd38070c5d8368940bad3d1858a186d5043348136e0810590375610615be060e201437c03f21c57cbb169710285b8082c6c4fc8d2273045ac811db2d42ad230dec845cb150ea8411cc2519b0642890a1280d8020393a050ce283d0bed4c42b47062d14ce343334d344258f06560c14d812015fcd9d8907c1b00386b1209f010a7b0d09e433a771ca9d447a7320a1c4c883b00a51400f5300511cc030f01904c833770e56cc31b790e76d462b7b0236dc153810396f417b8703170c128a001427cbf90f001c7c4e8a50c2ac8ea3b65fcef180bb05f61bcb5a7f553e1c913bb60028d793b55faebd7d3ad5f2ead1b0000066acbb89011c9100b94001290c6d13f15b5705f4580c0d50432471f2904cca3f4084f48813b15d640dd5622bb17860388050d68f7dc40a0e381cc8d2273045adca0c8c845ccc712f0949932705a4200442b2f29240990d164024018360080e4e814338ad14ce581200de439db518ad344258907ce040e5bd05ed1c18d83052dec08db7054d4c42d8f064e1c0c5c304a5140083b00bd4c0103d0bed0ccd57f3661b00386b120ddc395b30c62800509f2fe29430a7c0429e433a7b0d01c4c8a771ca9cc82a7511f11cc030f01904c8310f001c7c4e907128ac8ea3bc602f0981a7f553e1c913ab46c28d7906f2d6eed803af5f4ed57ebad5f2000019ab2ee4284a21c6ac3f1a705db24312c50c37140b1c1020b8c11adf03091e24a6186e90e2be5d8b46462818d87784e2b20f84806c0101c9d0286715a299cb02401bc873b6a315a6884b120f9c081cb7a0bda3831b060a5bd811b6e0a9a9885b1e0c9c3818b86094a2801076017a980207a17da199aafe6cc360070d6241bb872b6618c5000a13e5fc528614f80853c8674f61a0389914ee395399054ea23e2398061e0320990621e0038f89d564751df30276cbf93faa9f0e489d5a36146bc83796b776c01d7afa76abf5d6af900000cd597720e2501cdca0c8e3c314c712f24c7832705b0acbc90b0a30603ab140ab2d04810d16402401b0f01904c830a001427cbf90f001c7c4e8a50c2ac8ea3c260628d790000066acbb86b12010a408ed6f807d8aa74b70105591d4760bec001ab1425dc35cb412001c369020d61864c0948f6240bb0152ea874b9a092de81cb8a08712505c19406ec3d1be91672a3d4d702735a6f4d59883523ccd38f234a3c4d18cf99a38a609c09765965a82295c134bc9cb0e26459611d01200d8780c82641887800e3e2743796b2f6aa0d8af7790b81de30176cbf9d82fb7568d80000314a1840203910e0dcab34212a0f4ba83b00b11cc054b276c3c0641320c43c00249027d4c0171f13b2b826bab46c000018a535a6f44ed173eec382f21246e01813000007c7c4e80407221c1b9566842541e97535809cd5988a964ee2398061e0312481307601609906ea60088780035e324d18cf34a3c4d38f23523ce5704d1484f0bb991362bddd5a3600000c38f1e3222768b92c61c6f5098064f4cbf8f86500000c389773224b109806a2c2778f86561c49cbb13a0e0628d783714a08a5a00ef76b41591d4760bec000030d827cc519121e0018d0af64424b8f86590c0fd9318c91c130bb2310d401cbc9cb6f807edc036704082df07d7140b2e30c771c0e6e50e10de5ad591d4784c0ddf30276cbf9d82fb00000c3609f0e0628da37724e5d89d1af06eac8ea7bb5a0001870a413e1c4938106988e25c82e1400284f8d06422e6128cd0700108517906e8721502d69c8d19323b076014a280121a2c80480382641887800286717a9802e3e0980385e3561ba611f576abf451af2000c38521ad0789f5910036281b5abc861a0071c003eb7a29ec4084970041a60d227a341aa00b6900366001d968038a19c5ea6009591d476abf5de301760bec0071e,
0x184c2819109291c311c502cb8c11ac98fc986079ab90248e1c52283c47e3e0a085a2760d2ab07b8a40d58d98506c010bb094072741c38186a608dc081c69a041bd81168e065a2838b860965f844b7a0be5c82eb6e0aa5984f9621385000a13e341a7234076014bc9cb0e2644868b23582c4a19c507a78cd589088e6019611d01200d8780c8264188780014a184a2801ea600b8f89d564751df302776c01daafd75ebe9d6af9146bc8000030db2198a27d14005d209f64868390801641a1990980649204fa980201200d8780c82641887800e3e274000036888f9222464148388493d0ae9000b93c01290ca613f1d9578adc5a14a9240994338a0f4f19ab12111cc032c23a02401b0f01904c8310f00029430945003d4c0171f13a000018372745011f24448cd5c8103eb10211c081c6987b2de9ac64e0b6159792163a6130a0644341ab01e6a802da400d9841166001d968038868b207a78e239806584740480361e0320990621e000a2801ea600b8f89d69c8d0d60b135624052861564751df302778c05d82fb00000c36c866289f44f8d007d62042381038d30f65bd358c9c16c2b2f242c74c26140c886827c0429eccf31520562861d84184d580f354016e081034e01edf00fb4801a1b0c54c208b3000edbe0fb2e80d5b806d2d00709e014284782792e29dd202753949cce4c870a720440871322434591ac1620f4f19ab12111cc032c23a02401b0f01904c8310f00029430945003d4c0171f13aac8ea27f552ef9813bc602ed97f3b05f628d79787244000019762ea3c010a7d4769ed05b23140c6c3bc2715907c24106010c9c169090cd0acbca0c02c82cf690b0a28447b20f1310603ad1c13c84c0310d1646b05894338a0f4f19ab12111cc032c23a02401b0f01904c8310f00029430945003d4c0171f13a9fd54800007219392744ec9e036b57b16c5481193a506a506016640685059ed4223d9078984f40860c075a382793e88662820ac808848c05dc402848215ee20502780266080b47e3e09d83448a0ed218d92821649f8526aa8c2ab07b8a40d6a807a8981e5a700f6900365d030968106df820b7207dc183f6fa1083500706c01036894072741c38186a608dc081c69a041bd81168e065a2838b860965f844b7a0be5c82eb6e0aa5984f96213909806076015248132f272cd60b12867141e9e3356242239806584740480361e0320990621e0005286128a007a9802902206438534e67253a9ca4ee9013c9710e26478f89d4feaa5591d4778c05db2fe760bec3796b776c01daafd75ebe9d6af9f0e488000032ec5d4508f00cc4200420c02c41c2420b3da42c28a111ec83c4c41e0ef0603ad1c13cc685a3140ab2e8184b40836fc105b903ee0c1fb7d08521c29c811025d00a96f27a5c4811731e01a80386d128e1c0c381038dec08dc304b6f417db70542800517712027cbfa1300c5e4e587132243459009006c3c0641320c43c0071f13a29430bb65fcec17dab23a85ed5406f2d6eed803b55faebd7d0a35e4000019ab12025d93a1798c192610469740c2e5839b8e0b2df82071e189c584c7060fe4993d91e4524384a96613e5b8c697e111e130377cc09db2fe564751ddb00766bf1d7afa000c38d58a10d65bc9e9792163361502d8482e5930976402d663064980142e5839b8a0a1c786271212e4989391a244868b201200d8780c826418350070da251c3818b86094bb890702072de82f6f6046db82a1400284f97f21e000528612f272c38991e3e275e1303778c05591d40de5add7afa146bc9daafd776c00000033565c48101641a64d059ed4223d907898a506a60c075a38279900b562815660050968106e2828b7207dc484b6fa10a468ef90216d0980601200d8780c826418350070da251c3818b86094bb890702072de82f6f6046db82a1400284f97f21e000528612f272c38991e3e275de301760bed591d40de5add7afa,
0x100029430945003d4c0171f13aed97f2b23a828d793b55fa1bcb58000069083631a2507213b0212e40553c94d4fa8353da0c4ea68d39aa12e224ec50a6b2c6ee49062704081c7039b7c0c2e506497603e6382469e1edad95daae1c6b18f948c4f59382d8565e4859282ee2bcba8532de128bc9cb21a2c89d9020d401c3899106c0101ca3869a0425c82e3582c4a19c51400284f98a0760141e9e3356242239806584740480361e0320990621e0005286128a007a9802e3e277c39224feaa4bdaa8564751db2fe784c0c51af276abf43796b00000d2106c63521c940d048a0f11f8f828216aab07b8a40d5a700f9740c2df82070629ac5a0b4f4161578a80d401c3899106c0101ca3869a0425c82e3582c4a19c51400284f98a0760141e9e3356242239806584740480361e0320990621e0005286128a007a9802e3e275db2fe56475051af276abf43796bf76b40000032741b18d17664c9189e88e48805ca000947e8112389a27e2b49e83aac457520a2eab82fa2c0606b4091aa00b98c19260050b960e6e282871e189c484b92624e468912e0054b99286422e61513384a335248132f272d54a4255690d56a44276408350070e2645bb872b6618da381996613c1b0040728e1a68109720b8d60b12867145000a13e6281d80507a78cd589088e6019611d01200d8780c8264188780014a184a2801ea600b8f89d784c0dde301564750bdaa8146bc9daafd75ebe9d5a360de5afddad000000d2106c2dc5d0bb10b250054b88912de128bb8ed2ea204b992891812e4303f900108350070da281c40286f807dc102070e061c081c6f6045bb872b88142dc041b7c0c2e1825b7a0bedb82ab6618c5000a13e06a6080b96a0365d80f6aa2f9a487a69e0d41b00407240aab87163627eae89aaa220a9186f6422e58a87548c9310823984a3360c8512145e61502d64c4f629834076014bc9cb0e2644868b255290955a4355a910d60b12867141e9e3356242239806584740480361e0320990621e0005286128a007a9802e3e274bdaa80de5ad591d4778c05d82fb76cbf9ddb0076abf5d7afa7568d851af2f76b40000034844ec810a04f8086438af4f61a13c8674ea2e13b8fb4e63e8bb094b060a6c483e2f272c38991e3e2753faa9f0e48800003628c69bd38070c1b45001748e3e520999ac47184f00a1421392283c9600e2ab10268855c1c00406e4901d80549204cd60b1890432298348be2b91f9c407a78cd589088e6019611d01200d8780c8264188780014a184a2801ea600b8f89d146bc9d6af900000d2113b64c4f4fc38a058e381cb82040e1c0c37b023718235ca0c96f8185c304b6dc150a001427c0d4c303d31c124bb01ed5c52b5b180d3c1a871323c7c4e9ac16314c1a45b10117c573810396f4d61ab12029430ab23a8ef9813c2606ed97f3bb600ebd7d0a35e40000193b64c0dc9200a13e0685084e97603e5803869e2f5a21573582c4d589014a1862410c8a60d051af276cbf9d6af900000c9dd560724080ba432de90492249026003a924647c910a08e90124f42b93f2089000ba431a09240994338a0f4f19ab12111cc032c23a02401b0f01904c8310f00029430945003d4c0171f13a00001a4647c9119313a2803400386d3de1acc638e072df00fb8a058e1c0c37b023728325b8083718235c304b6dc150a001427c22cc70492d406cc303cd6c603490f4d5c810360080e46845f2204f00493f1c9548a4d511b20ec029793961c4c89ac16250ce283d3c711cc032c23a02401b0f01904c8310f00051400f53005c7c4eb810396f4d61ab1202943086f2d6ac8ea3c2606ec17dbbe604eed803af5f428d790000069191f24464c4e8a02431a07444f9a669437c1e9e388e6019611d01200d8780c8264188780028a007a9802e3e275589cc3582c4d589014a187ddad000000d9355327a0e4680082163a48493d41e35505a8720e2b2951ab,
0x18565e485a394221bd058f720e1229109f83c1dd8d0a006c0101ca3869a0425c82e4260181d80521a2c8d60b12867141e9e3356242239806584740480361e0320990621e0005286128a007a9802e3e275daafd00000c508a003edf4615b80836144dcb501a6b0589ab12029430a7c0429ec3427733f61cb1b7f1396ec81a790ce9cccdd81200de439db518a9d45c58305320476b1513d4744c20e02c8343310801042d1c9070910783b90d16402401b0f01904c8310f00082c7ba110df4884fb1a14084c03176128e1c0c5c304a1b0783810396f417b7b0236dc151793961c4c8f1f13aac8ea3b05f6ebd7d3b55faeed8027f552eb57cf87244ecd7e000006285a40f01a0c9c16a470e29141e23f1f05042d13b0690acbcd560f71481a90b0a2d391a4180eb21c57b14140434590360080e51c34d0212e4171ac16250ce283b00a0f4f19ab12111cc032c23a02401b0f01904c8310f00029430945003d4c0127c0429ec3427733f61cb1b7f1396ec81a790ce5d84a38703170c12b810396f4179793961c4c8f1f13a9cccdd81200de439db518a9d45c583052dec08db70541b07827f552ac8ea3af5f4eb57cf87244ed57ebbb600ecd7e0000062858d0a02f30a81690b194c986813c0124ec872470e3144aca452948fca393f1c8504b7d563ff550a5d5229353547a42250c6c780360080e51c34d0212e4170a001427cc503b00a434591ac16250ce283d3c66ac48447300cb08e809006c3c0641320c43c000a50c251400f53005c7c4ebb55fa28d790000061b0780214f61a13b8e54ea23cbb0152e255d3e85d4f253539a0ab14299c1020b7c0c25d80f69e4f4ba8532de12a430f02f272cd60b1356240350070e26478f89d1400284f98a14a184b995d4feaa7c39222f6aa1591d476cbf851af20de5ac000030d8c6c7821198411a60050968106e382cb8a0a2dc81f716131c484b6fa10a4786b91a3be4085b0d401c3899106c0101ca3869a0425c82e3582c4a19c51400284f98a0760141e9e3356242239806584740480361e0320990621e0005286128a007a9802e3e275df302778c05d82fb56475051af276abf43796b00000c361732ba02daa8609801422c83ab8a0a09e00971212ca092a27e5de468912f272c9d92464e0b6159792168e50886fa4427c868b206c0101ca3869a0425c82e2867141d80507a78e239806584740480361e0320990621e000a2801ea60093e85db14299c1020b7c0c25d80f3582c4d58901400284f98a14a184350070e26478f89d69e4f5de3015647503796b76cbf851af276abf4000030d8c6cb89570c524c49b8e0725c00adca0c85dc491730d731c1248e098d6caeb8a05958c7cdc608c918684c303c9141e23f1f05042d3574395583dc5206a5e4e586a00e1c4c893b248c9c16c2b2f20d802039470d34084b905c6b05894338a2800509f3140ec0283d3c66ac48447300cb08e8a50c251400f53004c8cd5d2b1aa8380b20d0cc4200410b47241c2441e0ee43459009006c3c0641320c43c0020b1ee84437d2213e84c0371f13a5bc251750a7218782b23a85ed543c2606ef9810a35e4ed57e86f2d60000186c636d3c9e84698607ae382c6ae871c584c69c03e479149740c0b70152ea3c2df8202ee615c183f2e6610b89832f272c350070e26441b0040728e1a68109720b8d60b12867145000a13e6281d80507a78cd589088e6019611d14a184a2801ea6009919aba563550701641a198840082168e48384883c1dc868b201200d8780c826418878004163dd0886fa4427d09806e3e275df302564751db2fe2f6aa051af276abf43796b00000c3631b90c3c00493d0ae4fc8224002e91c38a450788fc7c1410b55583dc5206ad3807cba0616fc1038307f21c942490264ec8106a00e1c4c88360080e51c34d0212e4171ac16250ce28a001427cc503b00a0f4f19ab12111cc032c23a02401b0f01904c8310f,
0x15f4ec17d800285d489eb4748c915a234a6a6c9c8700513e0b421dc24292f868ab01ccc78db1ad032c4c4b1793961c4938a50452d00730f02545c9621300dc7c4641320cc88374c208a9f44ebbb600ef9813b05f6003a93476a6c9c8510c21c0144f9ab964278db31312cc7c68cb30672fc21db60237080c37a052e181958206363842b220dd3082286c4625dc4e87124e294114b401cc3c0951725884c0371f11904c833af5f4eed802b23a8ec17dbbe604001a3b5364e4288610e00a27cd5a7d13a01c359b80da0c9c3818b8610e450b097c3458f1b662625a59898b040c6c70854f81a13c8674ea23c3892714a08a5a00e61e04a8b92c42601b8f88c8264199106e9841143796b564751ddb00f0e489df302760bec003476a6c9c8510c21c0144f9ab2ee2740386b2c01b41eb7b0231f8355b7066c493986f2d6ac8ea3af5f40004f8703565dec1cb31306d98986a63e2c23f9609166e1910750d401c36832b040c6c70854f81a13c8674ea23cbb07770e061bd811b8610edb83397c08e590193582c48593321a76a1582d0e249c5282296803987812a2e4b109806e3e232099060de5afc3922564751ddb0075ebe9d82fb0005089eb4748cd4d9390e00a27cd509036e9e82c2af1506b0588a50452d0077bb5a0ec17d8002844f523327e3c27cd51760ee0853d8684ee395399054feaa7c39220001c13a27c4f05dc3409291c130bb2310d401dc502cb8c31c3796b564751df30200027c383220d81d42c27b29c5dc5858f06522c2000028491b8f1aa55ce198f86d0c25e4858ca21a2cb8f88c01289087a570005089ea4664f0ac1697921632a1502d48e1dd931a62780249d8982821649f85289837aa88750700101ba306a802da700f6900366001d97406a5a00e13c028508a02867141e9e33582c4d589014a184868b26584740480388e6018780c28a0041d80582641ba980221e0038f89d778c05db2fe760bec51af200000c0614cabc571211028b6201ab01e9841141c00406e8c1aa00b980075a700f974068a19c56900365a00e13c028508a03582c41d80507a78cd589088e6019611d01200d8780c8264188780014a184a2801ea600b8f89d760bec51af276cbf9de30177cc080000327626066c24172428bcb201350a816d5c17ec98d3459074434590380080dd183540173000eb4e01f2e80d14338ad2006cb401c278050a11406b05883b00a0f4f19ab12111cc032c23a02401b0f01904c8310f00029430945003d4c0171f13aec17d8a35e4ed97f3bc60200001a4727a1dc38a461d35585ea3f2dd14c2d1400eac6c3ba450760e002037460d5005cc003ad3807cba03450ce2b4801b2d00709e014284501ac1620ec0283d3c66ac48447300cb08e809006c3c0641320c43c000a50c251400f53005c7c4ebb05f628d793b65fcef1808000075443a8ad8b02fc9f009aba2689e9a66426a59382da5264e15979418059059ed216145088f641e2620c075a382798a08248c05d1f8d048227d0980649204c868b20700101ba306a802e6001d69c03e5d01a286715a400d9680384f00a142280d60b10760141e9e3356242239806584740480361e0320990621e0005286128a007a9802e3e2752283b276409218d9760bec51af276cbf9de30100000ea89400ea0249f96d27a38ca19c507a78cd589088e6019611d01200d8780c8264188780014a184a2801ea600b8f89d00000c9d14047e3400493d0ae4fc8214338a0f4f19ab12111cc032c23a02401b0f01904c8310f00029430945003d4c0171f13a0000193a2809044f8d02823a51f9eb48e2098a89ea3a2610701641a1999382d210022159792168e50886f4163dc83848a4427e0f07742601ba980221a2c80480361e0320990621e0038f89d48a0ec9d90248636400003aa2c6c3b8d02821651f9eb48e2092283baa01ea260796903c18a89ea3a261070162764910686664e0b484008,
0x10ce9d447f872440013e0702ee19c0410d25c42c7390919841c3f4161fb0646e0080360147b10f00001c0a319232c4c8c31433dc7cb527a043610612792e32044097402a5dc781710d29d45c1732245bc772771f69cc7d47f07b60c14c851c16241f17939600c0627f553e1c9117b550001bea7c0e0de9c006d1e0020868b220e1fc8484701200e0e87682e1d0859e561e04a0990621e0028b92c4260180071e62ac498c0051ec1a13c867f0e4880027c0e09d0bb8f0022de8b05b706760818cb2032d1907c7e0d4c783c3120e8c44d2d260e1464a1c1608f05496a1002c4200420f32441c3fa0d1ae82c6b52134f0743b52e174c64c1326319215179764621a80386d07d6204221300cd2006cb401cdf00fdb806ce28165c618ee381cdca1c2e040e5bd14f2e0081793970acbc90b3ca0100d8070284345900900704c8310f001c7c91ab23a8ebd7d06f2d600c063b55faf0981bbe604ec17d800ea46b523b4d13ec543830e4fa394e60a509aac0e8caf12ad291334310e0e00203715e27c074b501ad246855107752c6c4471d51342903b00bd4ce09453bd1389b7bb5a0ead1b3b05f60009f9ad078914578c10d401ec289b0da2513e0b92f272dc40286f807dc3818702071bd8110e24f2e2050b70106e1825b7a0bedb82a2ee1945000ae3c2bc5284d98202e578956aa181a18a288e3aa2c8ad13e03a5a80d692342a883b89a1481d805ea6704a29de89c4d83796b564751de301760bedddb0076abf5d7afa146bc9d5a360004fcd683c48a0dc578040723781b8790000f01d550898d246817464e4c40201b01200d8d0af62e44587938644249889e66261a98f8b091c312432342ec252458409064063f83d8fa57e3d9b20d801c358c1b263f2c289b4f82e4bc9cb0e2341c502c7100a1c10206f807ee3046b88142df030b701066181e98202e5d80f96a035ab8a56aa181a787b6921e81b00470e061c081c6fe271bd81168e065bc8736ee1c81ca26b86096de82fb7640edb82a96613eda8c5b6618da59d11400281d805aa20eeab83c89c4da2c8ad8b63b00381442601a0990621e001589cc0060303796b564751df302778c05db2fe760bedddb0076abf5d9afc75ebe9d6af97568d851af2f76b400003cea49149ff1e35a2904f0af036014090093d2c38da00702904c8310f00145c9621300c00c06000e3c291bb3466f4e0c388d00d09e46da751705d84a58f06560c1486c00e1ac509712ee5bce99793961bcb5800ea44fdbd38070cdf5c4a7c0e02e43417602a9d4d01751025cc2da7933b64044480085610609793965ed540006fae253e0702dc5c0358a10124ece693f39c000a11442788f92114007a2802f83c11d11c85800ea4d092294113e27c1b0040d401c1e9e30da1862398063c1e1878126582840201b0125cc03814a68a2a8b92c4260181d80555e2a1c3818b860941c9d06a608e5f84468e0665984f69a0425c82e68a0e0d60b1962138a2801ea600a9307041a34e8d9440de5ac0180c75abe5daafd75ebe9ddb00564753ddad00009f0a1246e3d048d50a41421c1089090c21a13a88f2ec054ba8812e616d3c99d90010ac20c16f807edc0412e25dcb79d396a0349f0096921e89eb3228223aa883b48805c9d8aa47e7ad209f6486838a280149204fa980268a0e25884e2f272fc39222f6aa1591d4760bedd6af90009f0a1246e3c284d683c0e00dd0886b21227cdb10b156c891941b1bac98ba00403643459009006c7c68b17316c4c4b3113dcc3c8acbf0892dc634b309f2c4274af0f8280050a52c304c8300702884c0371f11800c063bb600ecd7e3af5f4eb57cbab46c28d7900013c438d589e4968400b10801083c6a10720f47c7f415348c5cc5b113dd2dcf94b14e46b0732b129f6dc19cb213c9f44e9aa1205e4e587124e294114b401c42c9990d3b4c3c0951725884c0371f11904c8320b1ac8346bd2e1750ac16baf,
0x113e6b41c82d0104252c9074b10bd67c2d59c0200db2a4deca137005121259774945dac98c61764621a80386d06563842a7c0ee01c0a10f000df00fdb806ce28165c618ee381cdca1c2e415edcc5e8e495f5ce5ea5e4e587111e42c6510d2ec00c0606f2d6ac8ea3c660af11823c2606ef9813b05f60038f24628427d5735327ae19a3b7a3541dc0d80915201409176274c389380702904c8310f00145c9621300c6bc1b8a50452d007003018ac8ea7bb5a0ec17d800e3c27c3888f1904180420a02c8346990908e844fda0f3f546c8d4170e8024d6d2f446c4c8c58305201028b270ee9e82c06c4625dc3397939601c0a21300dd4c0142b2f242c6510d2ec43c00000e3c918a109f55c4f5bd1aa4f81c03b834274026290bd27e2bca088eaae0f1220bf27a1252385c89628ea78a40700101ba302867141ea1868e065ad0246ac079aa00b6a01b5a700f690034d60b135625a59833b6c045bd0296243f60b88fb041440401b97406a5e0899800766104598c22c528229680381d80528a005d7afa5647500180c760bede130377cc09de301770bfddb2fe0005e0bb09f0da018877520081458f2740429dce427347e5c80a9710d31fc1eb7b0236dc199750a89e46dcb203322c2058f064d1851b8703112824dc30864f004cbe0464ec1a3520ad1485e93f15e5044755a16f55c1e24417e0e00203d3c00dd181450020ec02b5a048d580f354016d3807b4801bd4c159ac1625bcbeb2c44a6ac46a7b2d491c91943384018131793972e80d4c003b30822cc61161b1189770cee08105be0fae28165c618ee381cdca1c26bc1b8a50452d0077872449fd5497b550ac8ea3af5f4eed807bb5a0ec17dbc2606ef9813b65fcef1808004f81c04ff1f1d00249d88027a0ea2d15c8b02fc9f8e4abe532ae8da4843a0a08e928a0051f8e3000509237526aad5dad83c0729105f809276710a096e27e5b49e8e328a00400142ea40f11f8e315c4e804c5e2bc4f42b93f20958ccca4002e504749450029240980028491ba935b0780e52224247c3a00ba451b090ca2a4132a8fcfe00048c922a58d235f528a30380089182c03746050ce283d430d5005b500dad3807b4801ad0c361ac1632bc8d9ab0aaabd093151b90603f10601042c2890d1a49ec8c3121fa42423c1711ec38019450020ec02808037d4c0100702904c8371f1196e01b4ba0352f044cc003a294114b401c00c063b05f6ef180bb85feed97f0002f05d83689fb040108705114f2e0085bc038d30ad380128dec08c5021ee1c0c5b70664f804dc30864f4884b20325042d13b0692f811c5e2bcd185245217ad482b5631f35382e5570e3568418380089182c03746050ce283d430d6812354016d4036b4e01ed20069ac162abd5a1ab2fcc9d1231e350c6ca9b142390a899c234ab07897c190a32e80d5be0fb2f044cc003b318458a50452d00703b00a51400f53004ed57eab23a8ebd7d3bb600ec17dbc2606ef180bb85feed97f0002f05d83689fe3c02587b134f442c289378ae8a8a00096a608c9e83a27e3b09d88097e10e2c0bf8b4572e1018aba26aaf91770c4e523058070010a19c506e8701ea186ac079aa00b6a01b5a700f690034d60b155eae8d597e6468899095463486d8a11c84c7661210983e4c20c8e897406a5e089980076e208a984114528229680381d80528a007a9802776c01591d4760beddf302778c05dc2ff76cbf80017613fc7804b0f4f44346901cb7a29dc003e970042c41196983493d05827a1dd23946a966bc1c0042867141ba1c07a861ab01e6a802da806d69c03da400d6861b0d60b195e46cd585555e84991a22630b1d8a8dc64c6b6131d883a7560c0cc8565e48400821a4b8858e720e32edc03697406a5e0899800766104514a08a5a00e076014a2801ea600b8f88c61c00e09906564751daafd760beddf302778c05dc2ff76cbf8001760da27c8700982e23c34279,
0x101c5140083b00bd4c013b05f6ed97f3bc602f0981bbe6040038f00513e0f0d6b1a0e28f93a0212e00553c8db4f64653b8fb4e63e8ba8542e6448b79e4b1e0cac483e916102428e08fa57dc38180d88c5c081c6f21cee18432ee19ede8a7b6a5925f0234fa3965c0109600e1a90566982f1a21b0ab420eaa099a98520bc9cbf0e4893faa92f6aa1591d4776c01daafd75abe40075261c27c381ad072c458ab1963e91c5d8bf48e1c52283c28671400752078d55abb5b072c6aab8710352ec5a09e13ced97f00021cc68d58b4012504ee93f3b84f47593b21b128ac44d176000a23466925081e8a0289468a8a1047305c7390a010424661070fd064a930f024c492eb152f80100d90d165128ac44d176024e903c38a01c0a75300504c8310f00145c9621300c00c06000e3cd19a49431302ec1e1c78985f0a10a0072291a38316a8219a705d69026ec1898b20222c50a6b08304bb2310d401dbe01fb700d9c1020b7c1f5c4028b882283796b564751de30176cbf9d82fb001d498a9ab13f2cc38247a9e8f9222424809f43608a140504e793d24c0f0020374600ec02945002003a923e4889092034969ed541c1421401a8bb0948fe0f4003132f0de9c33800da2f55834d41f6f00e34729ed2109b801281b118ab01cc5dc33db806c5e4e5b7b022ac8ea3b05f6003a931362ac418c31f13e1c2db38648e6b13e0af4964f03b94324a9104ef530044200410719642c7390d16402401b0f02545c9621300d04c8309e13c43c00000e3c01593c174226aedb24613a3993e89d56253da92da68c5601e0e48ae98a259dc27c024d68382762a89ea4a688838a197048405ca08e928a00524813ea600a58a716226968c94382a4b4bc9cb0e223c4f09e47e7ad209f6210020838cb21639c868b201200d87812a2e4b10980682641887800001c7802b2782e844d5db648c9104e85db1430da787b90e1281b0042dc0541c8562e616cba8542ee1a8b88696a6216400c29161023f83db1e0c83600770e060358c1b8610ec289b97c3453e0e663c1e158a13a4c1c1a48d042005a2685241e7e49f009a5087c9d8aa84a4c88400820e32e0b151a36241bd811b6e0ce590966242381e8a02821dd068d741635a970ba8565e4859e500806c868b201200d8797e64c25d9106e6402d58d0b4628154d50b14865251f94735a0b6ad0b7aae0f2a994aaa20eea699600e0510980682641887800076014a2801ea600a5d01a9800766104598c22c52822968039be01fb700d9c1020b7c1f4bc9cb0e223cbdaa80de5ad591d4776c01d7afa006031db2fe760bede130377cc09de301001c792309f2844f12287702c844a220f4fe82c6b20d1ae0010952fa362400b20f50a84437d265974890d4233af07c2410601042423b1e36d05c3a21300c82c6b20d1af4b85d42b2f243c00000e3cc6d91b272180148531211c3d98ca7662625a5c8a79660cede01cb6c045c003e6f40a4360070d6222c1031b2221ac40844f839958a166aa3fdadadd698b61a315807823a2f2638b033a28a60896777a9802b94385c4028b88228bc9cb0e223c0201b01200d8797e628154d50b114a08a5a00e8264188780000e051daafd75ebe9591d40de5ac0180c760bedde301784c0c0071e13e914d61410ee78a329b12802809e9260780101c82d06e1e9b01426900341d80528a006a883b286497a980247e51ea699648265ea79fd486526a994a96803a66168790b81d82fb001c792324513e6b41681b00a0b40480364c25d879153541ddbd811b6e0ce5901995e255a5ad668c28da2ad268621e27a5f89412624a5b88e429c3818278026e184327e14a5f0232821689d834898379a90568a42f4038148264188780028a006a58d249204ea6996aa20eea994aaae0f2ad0b7286497a980298c22d578a86900365a00e69c03e5d01a006031591d475ebe9ddb0076cbf9d82fbf76b41e1303001c7923245,
0x104ad141c4b109cd34084b905c5e4e597b5501bcb5ab23a8f0981bbe604ed97f3b55faeb57cbbb600ebd7d00000a284d683721c1c0862472761a1143232aac587f52b1ab4786a20e02c8346bd2e174c98fc38e072e28165ca0c97182321166082c6442715931c124c303ce08101060110acbcb5b180d5c52dbe06042d2610915517c5745b1012ec0793a012d3c3d94113f55c1e24402edec08db7054dfc4e5bb206e040e5bd05ee1c0c5c304aabc543430d92bc3e14500292409a4140490c6d55c17c4f41d13f15a8fc7194338a0f47fc580c1d4c1590d16402401b0f02545c9621300d04c8310f000ac8ea3c2606ef9813b65fcead1b7bb5a0eed803b55faecd7e3af5f4000028a135a6a81bb55e3c1c12307b0125044f93b1549100b93f15a4f41d24713490c6d4580c15705f24145cd50630360080e51c23f1c650ce29080100f42f90b4721c4da447300c3c0951725904c95a1300c43c00211328434849072f1c7c135293550950f007440ddc395b30c6d1c0ccb309ed0c364af0f8d34084b905c0ec0294500292409f53056ed57ebab46cebd7d2b23a8000028a41426b4d5320134106dc81f96a035be8a16921e4b7a4d89a164a00092764389f9368a256627ad527a32aaa099aa42daae89a482362a705c48c1613d9a14fa218bb9132e2246c808891812dc4028b881426080b55e2a1a58b396e31ab41e865847a180d049204c1b0040728e0a19c569a0425c82e28a0041d805ea60ac1e85f88e601a186c95e1f0350070da2f58907482c11dbd811b6e0a9c081cb7a0bdc3818b86094bc9cb62c3fa8f0d463069e9019241c0590686621002085a3961e04a0992ba2e4b08780020e5e08690901288612a1e416a1908994a526a909806e3e09803a20760bed591d4778c043796b776c01daafd75ebe9d5a36766bf3ddad0000014509ad354c803835418c0285084f14a1365901995e254d60ca3562784f8de6c08b1a311f6aa2f9a18a206c0101e9268c87862504921e0001d805ea600851af275ebe9d5a36001c781c54fad311920320ab84f4650b135a02cd58b514a08a6001d968039d82fb778c04003206a827c6f0164221c1078d4a4e1e28f8fe63e20d8b8b6ab6806a9a920008490500541891d208d80124fc721411d29080ba450ee4ec5513d09291c2e24132f12c51d4f1488fc7194338a0f42fb4310e51400c4730152c9da49027d4c01000e3c27d87109626d181c87747c9d01097002a5bc771733d49e46da7b2329f4422771f69cc7d1771605d42a4851c120c80d8f0656241f48b0801b069381038dfc4e5bd14f6ec90cb80212d859b4c178d286fd541335485b3180ecc586eb153cb0708441a1565e4e587111ec3c0951725884c0341320c43c007872449fd5497b550ac8ea3b55faecd7e000e3c0e5239ad13ee1802b1f21621076c800845d91886a00edf00fdb806c1bcb5ab23a8ec17d80013e1c18a06c1a4020869db2165ec8497a20e4d00010e8603400d8050e20240189e014c3ca331b400284220a52ce9185dcbe047318c71ac194d8116b5a5b8d482b56840b5894ad5a16f55c1e54b1b001c0a75300504c8310f00000c060a35e4eed803c26060038f1aa0780e5228bb54c9f07359d40c5e4e5b8631adf8f9b7827cdd87a37a27ee547a871192ac5229ae04e6a4799a71e4694789a319f334714be2cd2d8dfcb22412c0df4ae09a29058fbb5a06c57bbc85c0eed803b35f8ebd7d3ad5f2ead1b000ea46a9b09ac1940285084414a59e5f02313e0b66318e146bc9ddb00784c0c0071e48ad4dada4635a2ec16a4402e91c5da433fe90549d570e2c783c5260e08400b3180ecc50a931034882c6441c0ff0603f41420e4180420f5088354190b25e424eb52359507d64a4902643459009006c3c0951725884c0341320c43c0007111e8fc71b5603d30822b5a049318458380080dd183540173000eb4e01f2e80d14338ad2006cb4,
0x107f6e40fc870a6df45097402a5bc7748545f6208ca7a0b092409aaf1508fc718360080e51c34d0212e41714338a5140083b00bd4c011711225cc77c8c0961a80386d128e1c0c5c304a5e4e5b7b0236dc153810396f417800e3c6b4d503c1421c1c49764f8c652305813e845411080114816310b21041c3f90d16402401b0f02545c9621300d04c8310f001c7c1300000ac858cc1c1f05840180c0006ac5280c06eac8ea7bb5a0000521af06e2a3ddad0000abcd68a82e3e1c910000e09e4ba8f7395e1c910004ea5d47b1c9f0e488002732ea3b4e4787244000382772e63a51ff87244001399731cc389e42e0001334528e25ecf2170000143742660e42d2f2170000ba027c70967784c0c004c714a378323c260600050cc6b9419070bc2606002e509f19422de13030013184f88b08cef98100014330ae304618eef981000b8c27c6384577cc08004c213e114e03bc602002608a518c141de301000286605c40a0075de3010013004f81d04aeed8000014370c12844776c00000a197e11021bbb6000004fcbfb8610c44bb85fe0025e09f112595db2fe0012ec528c5060ed97f0001432eadf0300faed97f000b7c27c3e81a76cbf8004ba13e0691abb55fa0025c0a515a0bddaafd000286de82f05ced57e8001432e4170a776abf40009fb7b2e453903766bf0000a1b762a890bb35f80004fdbb96e298113b05f60025a8a5044105d82fb0002865a5b80820d9d82fb0016e04f83601cec17d80096827c0712075ebe8004b214a270153af5f400050db705413dd7afa0002865984f066ebd7d00013f2cedb83337ceb57c800960294490c575abe4000a1b6a230273ad5f200050cb109c135d5a360012b85284d0c6ead1b0001436cc3187c7568d8000a195e1f0a82b23a8001ca5d10f60e5591d4000e3ae5839058ac8ea00071571c1602856475000388b8a0a00c2b23a8002e1387030081591d4000e0adf820038ac8ea000b78e040e09c564750005ba6fe1cc0fab23a8001be5b903e045591d40016d9bd8110e6ac8ea000b68de439072564750005b26ee17810a7f5520013d2724f89d93c27404209cd8af70006a0d21a635c688d51ac04e054bdaa80005d0bb1722f05b8b801501428d7900013c2905000a00e1bcb58000e01b03500703600c0600000c0100401b02545cfbc1349ec382f21246e4384600604c00002f1f04c054b892a2ee19cb985b4fa174ba8532de12a40042b1429a4303f0d401c368bd62446a8d0d3418059078d5a54555910926301d9058c884e2b20e07f20c0208489f2168e508870704081be01fa4e1e2df030b701058f88397603e5a80dab68a5a78356921e62b1378a616a268592800249d86848c1ecbc9cb21a2c8389b401200d87812a2e4b209906426018878006ee1cad98636f6046db82a702072de82f70e062e18256a608e5f84428a0059009a27a0e89f8ad2867141e8ff8b0183a982b2f6aa03796b564751db2fe760bedddb0076abf5d7afa7568d800005148284d69aa06ed578f05a2545c00a9730d69f42e9750a65bc2548e0996285348607e1a80386d1285dc4938a059718234c303cd5cadd5f22edec08db7054e040e5bd05ee1c0c5c304bd4c15979396e08105be0612ec07b4f06b14c2d17b5501bcb5ab23a8ef9813b65fceed803b55faebd7d0001426b41b87048e5058cb2212401c368e00d61324218291e2483796b000e0038319644e2cbb8923f28380b52843e8343320b2d909499009006c3c0951725884c0341320c43c0000000ac878f21021227c3417602a9d4d19711265cc35a7d0ba9e4a69750a65bc255963772483148e0996285348607e1a80386d17ac483a41608e4200438e072e281638204042c8410720f728325c608d6f81841d0ed054d24c704930c0f4bb01ec644cb11290d6c6035714ad3c1ad552b353568c5f15d16c4045306914087448218dec08db7054e040e5bd05ee1c0c5c3,
0x169437da60bcabe45ea90b64fa16aaa09948c2fd228bb3561b99195562c3fa958d5a3c3510701641a34e8d91a6261a10886fa448698c076416322138ac83e1220e07f20c020848660700118d0712867141d80528a007a98026f807edc0366a802e6001d6ac07a610457140b2e30c76b40926308b2f272c362310e223e1597921a2c80480361e04a8b92c42601a0990621e0038f826000014d689f06c5d88503c02c3c1c081c6f6046de8a7b6e0ce5c010964065a60bc68c2913e85aaa8266a705c48c2fd228bb35625d938baa5e2428d1514260183888f6f807edc0366a802e6001d6ac07a610456b40926308b286717a9802e3e09a0b8cb6301da0e07f000014d689f0db0a81e03920ec4c340164221c107992a4e1e2909a763e20d8c89948c2fd228b7ab6159a982397e10ee101870c1a2aa8bc69a0425c8a7b78070b797d7003c0b88694f64613e8314ea2e23f83db060a5bd811b6e0ce5901968c1dd8907441a1990596c82c11c0480361e04a8b92c42601a0990621e001be01fb700d9c1020b7c1f5aa00b980075ab01e984115c502cb8c31dad02498c22dc7039b94328362310e223ca19c5ea600b8f826000014d689f2ec0f01c9090cc0853b8e94e6398b90154f236cba854b1e0ca458402f272c000702ec1b53a27c4f45c0b73860d0045bd160b6e0cec10319640663f06a68c1dd8908e210020859e564c6318a0d26441d4350070da1848385a4f819c868b201200d87812a2e4b109806826418878006f807edc0367140b2e30c771c0e6e50ca2f272c3888fe3e0980000535a27d8d83948e5dc308a6b741ce5b0b36fc405a50df904446a90b662c3760d0ab2140208486121a2c80480361e04a8b92c42601a0990621e0008385a4f819c3888fe3e0980000535a27c1ca472ee1b430811b6e0cdbd03d9640663f06a68c1dd8907482c11d8781282641887800a2e4b109806e3e0980000535a27c1c9770da424308bcaa8265a68e56301d98a1528381fe0c07eea60098781282641887800a2e4b1098060e223f8f826000014d689f07291d3e9070b42ac851b68363759123264c5d18f8b062e445889e6916101898bd9064063e95f0d801c35888b222193e0672ec161c4028b881426080b6aa1681b0042f272c1ca380e26d1c3818702071a68106fe1cdbd8116f21c9bb85eb86096de82f9720badd8aab6e0aada88cb6618c1d80521a2c8048032867141e9e388e6018781282641a8b92c4260199611e8603408780028a007a9802e3e098000051486b4d50a10b01065a80db7207da48796fa2e62685227c024a08ce27a1262ca2b89647c9d868ab880ea705c48c1858907442027e0b0472100208590820e1fe0e8766321613e886b20220350070da250868b201200d9009a68e0665984f6f6046db82a702072de82f70e062e18252f272c389b46ee17ad98637100a2e205098202daa85a06c0101ca3869a0425c82e2867141d80507a78e2398061e04a09906a2e4b10980665847a180d021e000a2801ea600b8f826000014521ad354284bb058344c591938a058c8cdb5c642a42d1ca110e0c99065270f12e818596376c7ca75bf040e381ccb40829e810d8f370e0c1fdca0c96e40fa791ee9cc76c8e4d92282a4870a731c123130b8df45097402ad6c6054f23e5bc94c5f2211282493c0124fc8794119d144acc594575504c93b0d157101a460b043459009006c804d3470332cc27b7f0e76ec5509f03a5c4489731df23025a753409dd4ea7d10d6404406a00e1b44a38703170c12979396dec08db7054e040e5bd05e1c4da3770bd6cc31b88051710284c1016d542d0360080e51c34d0212e41714338a0ec0283d3c711cc030f02504c8351725884c0332c23d0c06810f00051400f53005c7c1300000a290d69aa1425d98c8580124f42b93b0689000bc5206a5042c93f0a49141da431b2d3807c4c0f35403d4ba060d2006dbf0412d020b83,
0x1131c7ce1142140001a31446920f41686006c0122c83a0728e09e1e72867141d80528a007a982b68a0e25884e69a0425c82e6a608e5f8440006b450b55692d5c1e029058e2d19dc608d64c7e4c303c000d68a10d69f5ab01602e9141da431b491d4cd500f55705f5685bc0d80224145c8fc718394700f450143130d2013354042d80a14cc1c97443db953781a80386d364d34083770bd2e4175b30c62800509f02cd1c0ccb3025264c3c7a2709f033b2d35cc38018711530c06841320c0200d90f00001c0a71f0ca0ec0294500292409f5305629406005004000d69aa2ee0480fb7d1836e020d851372d40680035a9f45086b690098143891117102859110d3040580035a9f45086b6a8084d7d4a28cd0cc7a4617f6c82f245176dd8d90380081b0038374601acde03d43050c4c3940f6d681235603cd5005b500dad3807b4801b74070cc611730822cc003b2f044cba0352d00703b00a51400f530561c454c7a270c3801c1320d264c3b2d35c0200d8070290c06810f001c7c32b470332cc09005004000d69aa2ee27c0b0070da0a4359bc6f6045ca07bb6e0cee80e113c02ac103168c6245084f14a0313e0670e22a64c98765a6b80401b00e052180d021e0038f86500a008001ad2ef2cc090092823389f9df27a3ac9d90d8b2b6e29ad989ab501c00406e28a23806286715aaa7a69e7d1a4a756842541e97598231a5d8c596a08a5704d076014a2801ea60ac001ad14a030049412164fc7513d2144ec9a80028850a238060080e4438372acd084a83d2ea6b0139af0426a4799a71e4694789a319e6ac064ae09a2900b54b27711cc030f0249240983b00b45c9641320dd4c0121300c43c0071f04c000028022c4418c817602a5d50e973412844b916f40e5c504179396e24a0b83280de09f3761e8df48b37a27ee547a871193c7c134ae09b2c0494b21392d4114bb18b304634cd1c42900b00000a6bc1084a2dc056430c32e616ec585d900309a7a27b0a26e29261692260a100928273c9f9ce2767349e9260780841c8776a6214ba8542ee1a8b886968e0c6c78329161023f83db060a43608a4f82bdc3818b8610d2283c97c3452194b47e662ad083a9c171208d8aac8018f078622696aa9fe48c27693070a3250d8c8f842027e0e9d582a4b48400820e32e0b1516f60468d89041a35d058d6b6e0ce970ba96425a15979624238859e52f272d930977140b19106e6402d5c10206f807d8a0550e223e6308bb8c31e61045980076df07db700da5a00e6342d04f09e3542c4d681628a007a980221a2c80480361e04a8b92c42601a0990621e0038f8260000145201602a5bc8a1730b72386248018564c7e585136d5c52b490f316c7644d0a44f80493b0425049b93d09315d14c4b23e0d80214338a0ec02945002003a937d706e2cbc54fab69f436b462e05d8ba3520700f0108152e61acb784a91c312430c3b263f2c585d6ae295a78358b620229834000e0dc59784fa1b4b81762e80dc9d8210b0280051ab13c27c0b03d04243c0071f04c000028a435a0591803602cd5005b4e01ed2006cc003b2e80d4b401c5140094338bd4c0171f04c000029ad07827c0b0bf48a0b5238612ec0588583e0700101d805286717a98026a802e6001d6ac07a610456b40926308b6341c78f826000014d683c13e0d80b04397c08ee10186a4159c3084ab420d230bf48a2ed8f0783561569307062a7950823961e04a0990621e0028b92c426018a19c5ea600b8f826968039aa00b980075ab01e984115ad02498c22c0000535a0f04f8392160f8c44ae0d86a8f1b420be51400f53004cb08f4301a111cc030f02504c8310f00145c9621300dc7c1300000a290d683d0420853c8f74ea3d8ba0152e24a8a000927a126258a368e06659833b6c044b99122de3b93b8fb4e63e93d9a26f43c2428e0b120f9bf873702072dd8a6b7a29c9f8ec2762025b0b39700422d15c,
0x80821a0048380321e000848022160100000008f05c010002120088441d00a00085804432020013120080020b8025900200131800a0020e8053025d807c7e008001890044d25d807c8400a0018c00536ade80306a0080023f0045cae000586a0080024200500e1c40206d00a000350042f242c66c2a35b09110b274dac84c34935d7234dc90d00243c000080045d807b8f01ce24068000da0151d71f0208440080021a0040d80500401c08800010008b13760121c402378014de80337d0065d807a11002e5402b83019c7c0800020e00cb91ae002dd804f1f02000108801001c7c0800021e0000a71f020000038110ca5d807800e3e0400a9750265c4081730245e40796f022000bb00f43add804871008e24068002ea04d04b760121c402383018000b981240edf401871008dd8048002de045043760121c40237d006000b88103961c4020002f203d3dcc70206b80080071e038a0cc101e6b800800712034a04bb01c6b8008007060313c4b801a6b80080070002c9f4b00166b8008006f00287a4ae0146b8008006ec0248b4b50066b8008006fa00c9fcb20186b8008006f40187accd0226b80080072a014648a40126b8008000e2010139a9026694029ab00c6b4009a300869c0900035c00479cae014000d48131e52b80500034e048710a4012002668111bc2900480098e040630a40120026080f18a29004800976038568a40120025c00d13829004800964030490a40120025800b09a2900480095c028589ad0026ac030001480240010e13dc7c4689f00c000d580601d2d40180013e018f8cb5006000d28053e12d40180034601001c1320c0200db0f2fc43c00007028c502af1f11a6a8588a5044014011ad0020025a803420c54bf30e00704c8300803643c00007029c7c469aa00229406005004000d68010a243c00007029c7c0086c462278050a100c5e4e58712785dc0975305629406005004000d69aa002061c3032b8610ec708597c08da9056ab42dd220bf4f83a1239230d88c43893c6ac07a610456b40926308b0700101ba30286715a700f974069aa00b980075a400d9680384f00a142018bb81214a030a2801076017a982b07a024001ad355c7c0081b00e89404a1865a780a2801ea60acd78376900365a00e6a01b65e0896a802e6001d13c028508062ee0485280c00a008001ad3540f40481b00e050049d2e3e708a100688c17c1e0096861b25787c28a007a982b00a008001ad2ec2840300f69e0d65d0308a60d2df820274025c183f27e74ca0a4d27a4a64384a2dc054b881706c0101ca382867141d80528a007a982b69a0425c82e4fa058b985b2ea206400426f807edc04196a035a48130d401c3689470e062e18256f6046db82a2f272dc081cb7a0bc3893c14a030001ad2ec2841e0090124ec5713d075178604580c0d6812354017318324c00a172c1cdc5050e3c313890965049513f2ef24c49c8d1229f40b0360080e51c14338ad34084b905c5140083b00bd4c1580035a5e05086b0785c40b8152e224cba85392418a4303f71c0e5c10202e61acb7914b94192df03091c1326382497603dc502c6b6301a7835b8c11a2f8ae8a60d26181e274025ab9e727a04ca085927e14a26079aa01e81b0040728e0a19c507a0b41d80528a007a982b68a0e25884e68e0665984f69a0425c82e6a608e5f8440d401c3689470e062e18256f6046db82a2f272dc081cb7a0bc3893c14a030001ad2ec285a48130104349710b1ce424661070fd0587ec191b80200d90f00001d61314105c7c91b130b89180bd4f23e9042bc4a09292409a3f1c650ce2a431b29141d805004003a93460780dea893d0260b41e0296ac059a40266a8084a2801ea60ada381996613c001ad1421ad3e816]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_5 : ¬ FormulaSat F_5 :=
  checkW_sound F_5 c_K_5 11 c_P_5 (by decide +kernel)

theorem lower_5 : ∀ t : ℕ, HasCircuitSize 4 f_5 t → 5 ≤ t :=
  size_of_unsat2 4 4 f_5 (List.range 16) (by decide) unsat_5

theorem eq_2_0_1 : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨0, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel

theorem eq_4_0_1 : (fun x : Fin 4 → Bool => f_4 (insertBit ⟨0, by omega⟩ true x)) = f_5 := by
  funext x
  revert x
  decide +kernel

theorem eq_1_0_0 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel

theorem eq_1_0_1 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel

theorem eq_7_0_1 : (fun x : Fin 4 → Bool => f_7 (insertBit ⟨0, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel

theorem eq_8_0_1 : (fun x : Fin 4 → Bool => f_8 (insertBit ⟨0, by omega⟩ true x)) = f_5 := by
  funext x
  revert x
  decide +kernel

theorem eq_6_0_0 : (fun x : Fin 5 → Bool => f_6 (insertBit ⟨0, by omega⟩ false x)) = f_7 := by
  funext x
  revert x
  decide +kernel

theorem eq_6_0_1 : (fun x : Fin 5 → Bool => f_6 (insertBit ⟨0, by omega⟩ true x)) = f_8 := by
  funext x
  revert x
  decide +kernel

theorem eq_0_0_0 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem eq_0_0_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_6 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_2_0_1]; exact lower_3)

theorem lower_4 : ∀ t : ℕ, HasCircuitSize 5 f_4 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_4_0_1]; exact lower_5)

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 8 ≤ t := by
  exact size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩
    ⟨(fun k : Fin 5 => (12 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (7 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (7 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6
    (by rw [eq_1_0_0]; intro t ht; have := lower_2 t ht; omega)
    (by rw [eq_1_0_1]; intro t ht; have := lower_4 t ht; omega)

theorem lower_7 : ∀ t : ℕ, HasCircuitSize 5 f_7 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_7 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_7_0_1]; exact lower_3)

theorem lower_8 : ∀ t : ℕ, HasCircuitSize 5 f_8 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_8 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_8_0_1]; exact lower_5)

theorem lower_6 : ∀ t : ℕ, HasCircuitSize 6 f_6 t → 8 ≤ t := by
  exact size_ge_add_two_of_restrict f_6 ⟨0, by omega⟩
    ⟨(fun k : Fin 5 => (12 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (7 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (7 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6
    (by rw [eq_6_0_0]; intro t ht; have := lower_7 t ht; omega)
    (by rw [eq_6_0_1]; intro t ht; have := lower_8 t ht; omega)

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 10 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩
    ⟨(fun k : Fin 6 => (36 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (14 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (14 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    8
    (by rw [eq_0_0_0]; intro t ht; have := lower_1 t ht; omega)
    (by rw [eq_0_0_1]; intro t ht; have := lower_6 t ht; omega)

end PEqualNP.Outside.V_meta_101805__k10.Helpers

theorem PEqualNP.Outside.V_meta_101805__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919372876210990700029485776896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919372876210990700029485776896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_101805__k10.Helpers.upperHalf, PEqualNP.Outside.V_meta_101805__k10.Helpers.lower_0⟩
