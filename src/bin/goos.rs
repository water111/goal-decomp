use goalc::goos::Goos;
use std::{path::PathBuf, process::ExitCode};
use std::io::{self, Write};

fn run() -> Result<(), String> {
    let mut goos = Goos::new(PathBuf::new())?;

    while !goos.want_exit {
        let mut input = String::new();
        print!("goos> ");
        io::stdout().flush().unwrap();
        if io::stdin().read_line(&mut input).is_ok_and(|n| n > 0) {
            match goos.read_eval_print(input) {
                Ok(x) => println!("{}", x),
                Err(x) => println!("{}", x),
            }
            println!(" heap {} allocs", goos.heap.allocated_count());
            goos.heap.gc();
            println!(" heap {} allocs", goos.heap.allocated_count());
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
