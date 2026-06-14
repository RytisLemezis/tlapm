open Util

type t =
  | Atom of string
  | Not of t
  | And of t * t
  | Implies of t * t
  | Equiv of t * t

module StringSet = Set.Make (String)

let rec equal left right =
  match (left, right) with
  | Atom a, Atom b -> String.equal a b
  | Not a, Not b -> equal a b
  | And (a1, a2), And (b1, b2)
  | Implies (a1, a2), Implies (b1, b2)
  | Equiv (a1, a2), Equiv (b1, b2) ->
      equal a1 b1 && equal a2 b2
  | _ -> false

let rec compare left right =
  Stdlib.compare left right
[@@warning "-39"]

let rec pretty = function
  | Atom name -> name
  | Not value -> Fmt.str "~%s" (pretty value)
  | And (left, right) -> Fmt.str "(%s /\\ %s)" (pretty left) (pretty right)
  | Implies (left, right) -> Fmt.str "(%s => %s)" (pretty left) (pretty right)
  | Equiv (left, right) -> Fmt.str "(%s <=> %s)" (pretty left) (pretty right)

let is_ident_start = function
  | 'A' .. 'Z'
  | 'a' .. 'z'
  | '_' -> true
  | _ -> false

let is_ident_char = function
  | 'A' .. 'Z'
  | 'a' .. 'z'
  | '0' .. '9'
  | '_' -> true
  | _ -> false

let is_simple_identifier text =
  let length = String.length text in
  length > 0
  && is_ident_start text.[0]
  && let rec loop index =
       index >= length || (is_ident_char text.[index] && loop (index + 1))
     in
     loop 1

let atom name =
  if is_simple_identifier name then Some (Atom name) else None

let rec collect_atoms expr =
  match expr with
  | Atom name -> StringSet.singleton name
  | Not value -> collect_atoms value
  | And (left, right)
  | Implies (left, right)
  | Equiv (left, right) ->
      StringSet.union (collect_atoms left) (collect_atoms right)

let rec to_smt2 = function
  | Atom name -> name
  | Not value -> Fmt.str "(not %s)" (to_smt2 value)
  | And (left, right) -> Fmt.str "(and %s %s)" (to_smt2 left) (to_smt2 right)
  | Implies (left, right) ->
      Fmt.str "(=> %s %s)" (to_smt2 left) (to_smt2 right)
  | Equiv (left, right) ->
      Fmt.str "(= %s %s)" (to_smt2 left) (to_smt2 right)

let name_of_ix (cx : TL.Expr.T.ctx) ix : string option =
  let hyp = TL.Expr.T.get_val_from_id cx ix in
  match unwrap hyp with
  | TL.Expr.T.Fresh (name, _, _, _)
  | TL.Expr.T.Flex name ->
      Some (unwrap name)
  | TL.Expr.T.Defn (defn, _, _, _) -> (
      match defn.core with
      | TL.Expr.T.Operator (name, _)
      | TL.Expr.T.Recursive (name, _)
      | TL.Expr.T.Instance (name, _)
      | TL.Expr.T.Bpragma (name, _, _) ->
          Some (unwrap name))
  | TL.Expr.T.FreshTuply (_, _)
  | TL.Expr.T.Fact (_, _, _) ->
      None

let rec of_right_associative constructor cx exprs =
  match exprs with
  | [] -> None
  | [ expr ] -> of_tlaps_expr cx expr
  | expr :: rest ->
      Option.bind (of_tlaps_expr cx expr) @@ fun left ->
      Option.bind (of_right_associative constructor cx rest) @@ fun right ->
      Some (constructor (left, right))

and of_left_associative constructor cx exprs =
  match exprs with
  | [] -> None
  | expr :: rest ->
      Option.bind (of_tlaps_expr cx expr) @@ fun first ->
      let add acc expr =
        Option.bind acc @@ fun left ->
        Option.bind (of_tlaps_expr cx expr) @@ fun right ->
        Some (constructor (left, right))
      in
      List.fold_left add (Some first) rest

and of_tlaps_expr (cx : TL.Expr.T.ctx) (expr : TL.Expr.T.expr) : t option =
  match expr.core with
  | TL.Expr.T.Opaque name -> atom name
  | TL.Expr.T.Ix ix -> Option.bind (name_of_ix cx ix) atom
  | TL.Expr.T.Apply (operator, args) -> (
      match operator.core with
      | TL.Expr.T.Internal TL.Builtin.Neg -> (
          match args with
          | [ arg ] -> Option.map (fun value -> Not value) (of_tlaps_expr cx arg)
          | _ -> None)
      | TL.Expr.T.Internal TL.Builtin.Conj ->
          of_left_associative (fun (left, right) -> And (left, right)) cx args
      | TL.Expr.T.Internal TL.Builtin.Implies ->
          of_right_associative (fun (left, right) -> Implies (left, right)) cx args
      | TL.Expr.T.Internal TL.Builtin.Equiv -> (
          match args with
          | [ left; right ] ->
              Option.bind (of_tlaps_expr cx left) @@ fun left ->
              Option.bind (of_tlaps_expr cx right) @@ fun right ->
              Some (Equiv (left, right))
          | _ -> None)
      | _ -> None)
  | TL.Expr.T.List (bullet, exprs) -> (
      match bullet with
      | TL.Expr.T.And
      | TL.Expr.T.Refs ->
          of_left_associative (fun (left, right) -> And (left, right)) cx exprs
      | TL.Expr.T.Or -> None)
  | TL.Expr.T.Parens (expr, _) -> of_tlaps_expr cx expr
  | _ -> None

let visible_assumptions (cx : TL.Expr.T.ctx) :
    (TL.Expr.T.ctx * TL.Expr.T.expr) list =
  let rec traverse cx acc =
    match TL.Util.Deque.rear cx with
    | None -> acc
    | Some (cx_before_hyp, hyp) ->
        let acc =
          match unwrap hyp with
          | TL.Expr.T.Fact (expr, TL.Expr.T.Visible, _) ->
              (cx_before_hyp, expr) :: acc
          | TL.Expr.T.Fresh (_, _, _, _)
          | TL.Expr.T.FreshTuply (_, _)
          | TL.Expr.T.Flex _
          | TL.Expr.T.Defn (_, _, _, _)
          | TL.Expr.T.Fact (_, TL.Expr.T.Hidden, _) ->
              acc
        in
        traverse cx_before_hyp acc
  in
  traverse cx []

let obligation (sq : TL.Expr.T.sequent) : ((string * t) list * t) option =
  Option.bind (of_tlaps_expr sq.context sq.active) @@ fun goal ->
  let assumptions =
    visible_assumptions sq.context
    |> List.mapi (fun index (cx, expr) ->
           Option.map
             (fun expr -> (Fmt.str "H%d" (index + 1), expr))
             (of_tlaps_expr cx expr))
    |> List.filter_map (fun item -> item)
  in
  Some (assumptions, goal)
