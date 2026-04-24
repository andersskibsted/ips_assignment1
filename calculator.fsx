(* ABSTRACT SYNTAX *)

type Value = INT of int

type Binop = BPLUS | BMINUS | BTIMES

type Rop = RSUM | RPROD | RMAX | RARGMAX

type vname = string

type Exp =
  | CONSTANT   of Value
  | VARIABLE   of vname
  | OPERATE    of Binop * Exp * Exp
  | LET_IN     of vname * Exp * Exp
  | OVER_LIST  of Rop * Exp list //must be non-empty
  | OVER_RANGE of Rop * vname * Exp * Exp * Exp

(* An association list mapping variable names to their values. *)
type SymTab = (vname * Value) list

(* Inserts a variable into the variable table. *)
let bind v k vtab = (v, k) :: vtab : SymTab

(* Look up the value of a variable. *)
let rec lookup v = function
  | (v', k) :: vtab -> if v = v' then k else lookup v vtab
  | _ -> failwith ("unbound variable: " + v)

(* EVALUATION *)

(*****************************************************
 * TODO: Task 2: complete the definition of `eval`. You may also
 * define any auxiliary functions as you see fit, to help express `eval`
 * as cleanly and concisely as possible.
 ****************************************************)

(* The evaluation function. *)
let rec eval (vtab : SymTab) (e : Exp) : Value =
  match e with
    | CONSTANT n -> n
    | VARIABLE v -> lookup v vtab
    | OPERATE (op, e1, e2) ->
        match op with
        | BPLUS ->
            match eval vtab e1, eval vtab e2 with
            | INT n1, INT n2 -> INT (n1 + n2)
        | BMINUS ->
            match eval vtab e1, eval vtab e2 with
            | INT n1, INT n2 -> INT (n1 - n2)
        | BTIMES ->
            match eval vtab e1, eval vtab e2 with
            | INT n1, INT n2 -> INT (n1 * n2)

    | LET_IN (var, e1, e2) ->
        let v1 = eval vtab e1
        let vtab1 = bind var v1 vtab
        eval vtab1 e2

    | OVER_LIST (rop, es) ->
        let intList = evalExpsToInts vtab es

        match rop with
        | RSUM ->
            INT (List.sum (evalExpsToInts vtab es))
        | RPROD ->
            INT (List.fold (fun acc x -> acc * x) 1 intList)

        | RMAX ->
            INT (List.max intList)

        | RARGMAX ->
            let maxVal = List.max intList
            INT (1 + List.findIndex (fun x -> x = maxVal) intList)

    | OVER_RANGE (rop, var, e1, e2, e3) ->

        let (INT v1) = eval vtab e1
        let (INT v2) = eval vtab e2
        let range = List.map (fun x -> INT x) [v1 .. v2]
        let evaledRange = evalExpsWithBinding vtab var range e3 |> valuesToInts

        match rop with
        | RSUM ->
            INT (List.sum evaledRange)

        | RPROD ->
            INT (List.fold (fun acc z -> z * acc) 1 evaledRange)

        | RMAX ->
            INT (List.max evaledRange)

        | RARGMAX ->
            let maxVal = List.max evaledRange
            INT (1 + List.findIndex (fun x -> x = maxVal) evaledRange)

and evalExpsToValues (vtab: SymTab) (es: Exp list) : Value list =
    List.map (fun x -> eval vtab x) es

and valuesToInts (vl: Value list) : int list =
    List.map (fun (INT x) -> x) vl

and evalExpsToInts (vtab: SymTab) (es: Exp list) : int list =
    evalExpsToValues vtab es |> valuesToInts

and evalExpsWithBinding (vtab: SymTab) (var: vname) (vl: Value list) (e: Exp) : Value list =
    List.map (fun x ->
              let vtab1 = bind var x vtab
              eval vtab1 e) vl
(* YOU SHOULDN'T NEED TO MODIFY ANYTHING IN THE REMAINDER OF THIS FILE,
   BUT YOU ARE WELCOME TO LOOK AT IT. *)

(* LEXER
 **********
 * A lexer, is a program which reads a stream/list of chars,
 * and transforms them into a list of tokens.
 **********
 * This example code is very simple and naive, but it should not
 * introduce anything which you have not seen on the PoP course.
 * Furhter more, we hope that you will read it, and get an intuition
 * about what is going on
 **********
 *)

type TOKEN =
  | NUM of int | ID of string
  | PLUS | MULT | MINUS | EQ | LPAR | RPAR | COMMA
  | LET | IN | SUM | PROD | MAX | ARGMAX | OF | TO

let explode (s : string) = [for c in s -> c]
let isA t c = List.exists (fun c' -> c = c') t

let digit      = ['0'..'9']
let letter     = ['a'..'z']
let symbol     = explode "+-*/=(),"
let whitespace = explode " \t\n"

let keyword    = ["let"; "in"; "sum"; "prod"; "max"; "argmax"; "of"; "to"]

let rec lex = function
  | (c ::  _) as cs when c |> isA digit      -> lexNum  "" cs
  | (c ::  _) as cs when c |> isA letter     -> lexWord "" cs
  | (c :: cs)       when c |> isA symbol     -> lexSymbol c :: lex cs
  | (c :: cs)       when c |> isA whitespace ->                lex cs
  | (c :: cs)       -> failwith ("invalid character : " + string c)
  | (_ : char list) -> ([] : TOKEN list)

and lexNum s = function
  | (c :: cs) when c |> isA digit -> lexNum (s + string c) cs
  |       cs                      -> (NUM (System.Int32.Parse s)) :: lex cs

and lexWord s = function
  | (c :: cs) when c |> isA (letter @ digit) -> lexWord (s + string c) cs
  |       cs                                 ->
    (if s |> isA keyword then getKeyWord s else ID s) :: lex cs

and lexSymbol = function
  | '+' -> PLUS
  | '-' -> MINUS
  | '*' -> MULT
  | '=' -> EQ
  | '(' -> LPAR
  | ')' -> RPAR
  | ',' -> COMMA
  | sym  -> failwith ("Unknown Symbol : " + string sym)

and getKeyWord = function
  | "let" -> LET
  | "in"  -> IN
  | "sum"  -> SUM
  | "prod"  -> PROD
  | "max"  -> MAX
  | "argmax"  -> ARGMAX
  | "to"  -> TO
  | "of"  -> OF
  | word  -> failwith ("Invalid Keyword : " + word)

(* PARSER
 **********
 * A parser transforms the list of tokens to an abstract syntax tree,
 * which reprecents the syntax of an expression.
 **********
 * The example code uses a somewhat ad hoc approach.
 * Later on in the course, we will see more systematic ways of
 * constructing parsers.
 *)


(* Returns tail of ts, assuming head of ts equals t *)
let expect t ts =
  match ts with
    | t' :: ts1 when t' = t -> ts1
    | _ -> failwith "parse error"

(* Each parser function returns the expression parsed from the beginning
   of the token list, together with any remaining tokens. *)

let rec parse_exp ts =
  match ts with
    | LET :: ID v :: EQ :: ts1 ->
       let (e1, ts2) = parse_exp ts1
       let ts3 = expect IN ts2
       let (e2, ts4) = parse_exp ts3
       (LET_IN (v,e1,e2), ts4)
    | r :: ts1 when r |> isA [SUM; PROD; MAX; ARGMAX] ->
       let rop = match r with
                  | SUM -> RSUM
                  | PROD -> RPROD
                  | MAX -> RMAX
                  | ARGMAX -> RARGMAX
                  | _ -> failwith ("Unknown reduction operation : " + string r)
       match ts1 with
        | LPAR :: ts2 ->
            let (es,ts3) = parse_exps ts2
            let ts4 = expect RPAR ts3
            (OVER_LIST (rop, es), ts4)
        | ID v :: EQ :: ts2 ->  
            let (e1, ts3) = parse_exp ts2
            let ts4 = expect TO ts3
            let (e2, ts5) = parse_exp ts4
            let ts6 = expect OF ts5
            let (e3, ts7) = parse_exp ts6
            (OVER_RANGE (rop, v, e1, e2, e3), ts7)
        | _ -> failwith "parse error"
    | _ -> parse_arith ts

and parse_exps ts =
   let (e1, ts1) = parse_exp ts
   match ts1 with
    | COMMA :: ts2 -> let (es, ts3) = parse_exps ts2
                      (e1 :: es, ts3)
    | _ -> ([e1], ts1)

and parse_arith ts =
  let (e1, ts1) = parse_term ts
  parse_terms e1 ts1

and parse_terms e1 ts =
  match ts with
    | PLUS :: ts1 -> let (e2, ts2) = parse_term ts1
                     parse_terms (OPERATE (BPLUS, e1,e2)) ts2
    | MINUS :: ts1 -> let (e2, ts2) = parse_term ts1
                      parse_terms (OPERATE (BMINUS, e1,e2)) ts2
    | _ -> (e1, ts)

and parse_term ts =
  let (e1, ts1) = parse_factor ts
  parse_factors e1 ts1

and parse_factors e1 ts =
  match ts with
    | MULT :: ts1 -> let (e2, ts2) = parse_factor ts1
                     parse_factors (OPERATE (BTIMES, e1,e2)) ts2
    | _ -> (e1, ts)

and parse_factor ts =
  match ts with
    | ID v :: ts1 -> (VARIABLE v, ts1)
    | NUM n :: ts1 -> (CONSTANT (INT n), ts1)
    | LPAR :: ts1 ->
        let (e, ts2) = parse_exp ts1
        let ts3 = expect RPAR ts2
        (e, ts3)
    | _ -> failwith "parse error"

let parse ts =
  let (e, ts1) = parse_exp ts
  if ts1 = [] then e else failwith "parse error"

(*************
 * When interpreting code, we lex it into tokens, parse the tokens into an
 * abstract syntax tree, and evaluate the tree into some value.
 * The definition of what it means to be a value, and an expression (tree),
 * can be found in the parser.
 *************
 * In this code, the evaluation of such a tree has been reprecented, should
 * be implemented in the below function [eval] {~_^}
 *)

(* FOR RUNNING A PROGRAM *)
let run program = (lex >> parse >> eval []) (explode program)

(* THIS FUNCTION CALLS RUN ON USER INPUT IN AN INTERACTIVE LOOP *)
let interpreter () =
  let mutable running = true
  printfn  "Welcome to the calculator! Type \"exit\" to stop."
  while running do
    printf  "Input an expression : "
    let program = System.Console.ReadLine()
    try
      if program = "" then ()
      else if program = "exit" then running <- false
      else printfn "Evaluation result   : %A" (run program)
    with
      | Failure (msg) -> printfn "%s" msg

interpreter ()
