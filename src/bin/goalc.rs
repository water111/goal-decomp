use std::process::ExitCode;
use std::path::PathBuf;
use std::io::{self, Write};

fn run() -> Result<(), String> {
    let mut args = std::env::args_os().skip(1);
    let path = PathBuf::from(args.next().ok_or("expected a path argument")?);

    if args.next().is_some() {
        return Err("too many arguments".into());
    }

    let mut compiler = goalc::compiler::Compiler::new(path)?;

    let mut i = 0;
    while !compiler.want_exit {
        let mut input = String::new();
        print!("g({i}): ");
        i += 1;
        io::stdout().flush().unwrap();
        if io::stdin().read_line(&mut input).is_ok_and(|n| n > 0) {
            match compiler.handle_repl(&input) {
                Ok(x) => println!("{}", x),
                Err(x) => println!("{}", x),
            }
        } else {
            break;
        }
    }

    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(_) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{}", e);
            ExitCode::FAILURE
        }
    }
}
